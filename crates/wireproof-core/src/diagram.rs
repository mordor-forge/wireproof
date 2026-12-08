//! Deterministic SVG string-diagram renderer.
//!
//! Layout: longest-path layer assignment over non-feedback wires (Kahn-style
//! relaxation, capped so undeclared cycles still render), one barycenter pass
//! to order nodes inside each layer, inputs anchored on the left edge and
//! outputs on the right, cubic Bézier wires labelled with symbol and unit.
//! Each wire label hugs its curve and is moved along it, or to its other
//! side, until its estimated text box clears every node, boundary stub and
//! earlier label. Output is byte-identical for identical inputs and uses no
//! external fonts, scripts or stylesheets.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::graph::{Composition, LawMap, NodeInstance, Wire};
use crate::mutation::{MutationDiff, NodeStatus};

const NODE_W: f64 = 230.0;
const HEADER_H: f64 = 46.0;
const ROW_H: f64 = 26.0;
const NODE_PAD: f64 = 8.0;
const NODE_GAP: f64 = 36.0;
const COL_GAP: f64 = 170.0;
const MARGIN_L: f64 = 190.0;
const MARGIN_R: f64 = 190.0;
const TOP: f64 = 100.0;
const STUB: f64 = 60.0;
/// Half the height of a stub arrowhead (`markerWidth` 7 at stroke 1.5).
const STUB_HALF_H: f64 = 5.25;
const STUB_FONT: f64 = 12.0;
const LABEL_FONT: f64 = 11.0;
/// Gap between a wire label and its own curve.
const LABEL_GAP: f64 = 4.0;
/// Clearance between a wire label and any obstacle.
const LABEL_PAD: f64 = 2.0;
/// Positions along a wire to try for its label, from the middle outwards.
const LABEL_TS: [f64; 5] = [0.5, 0.4, 0.6, 0.3, 0.7];
/// Text metrics as fractions of the font size, generous for a generic
/// sans-serif, so boxes are estimated without font files.
const GLYPH_W: f64 = 0.6;
const ASCENT: f64 = 0.8;
const DESCENT: f64 = 0.25;

/// SVG `text-anchor`.
#[derive(Debug, Clone, Copy)]
enum Anchor {
    Start,
    Middle,
    End,
}

impl Anchor {
    fn attr(self) -> &'static str {
        match self {
            Self::Start => "start",
            Self::Middle => "middle",
            Self::End => "end",
        }
    }
}

/// An axis-aligned box that wire labels keep clear of.
#[derive(Debug, Clone, Copy)]
struct Bbox {
    x0: f64,
    y0: f64,
    x1: f64,
    y1: f64,
}

impl Bbox {
    /// Estimated box of `text` at `size` px with its baseline at `y`.
    fn text(text: &str, size: f64, x: f64, y: f64, anchor: Anchor) -> Self {
        let w = text.chars().count() as f64 * size * GLYPH_W;
        let x0 = match anchor {
            Anchor::Start => x,
            Anchor::Middle => x - w / 2.0,
            Anchor::End => x - w,
        };
        Self {
            x0,
            y0: y - size * ASCENT,
            x1: x0 + w,
            y1: y + size * DESCENT,
        }
    }

    /// True when the boxes, `self` grown by `pad`, intersect.
    fn hits(&self, other: &Self, pad: f64) -> bool {
        self.x0 - pad < other.x1
            && other.x0 < self.x1 + pad
            && self.y0 - pad < other.y1
            && other.y0 < self.y1 + pad
    }
}

/// A boundary port: an arrow from `x1` to `x2` at height `y`, with the port
/// symbol beside its outer end.
struct Stub<'a> {
    x1: f64,
    x2: f64,
    y: f64,
    text_x: f64,
    anchor: Anchor,
    sym: &'a str,
}

impl Stub<'_> {
    fn bboxes(&self) -> [Bbox; 2] {
        [
            Bbox {
                x0: self.x1.min(self.x2),
                y0: self.y - STUB_HALF_H,
                x1: self.x1.max(self.x2),
                y1: self.y + STUB_HALF_H,
            },
            Bbox::text(self.sym, STUB_FONT, self.text_x, self.y + 4.0, self.anchor),
        ]
    }
}

struct Placed<'a> {
    node: &'a NodeInstance,
    map: Option<&'a LawMap>,
    x: f64,
    y: f64,
    h: f64,
}

impl Placed<'_> {
    fn in_anchor(&self, port: &str) -> Option<(f64, f64)> {
        let i = self.map?.inputs.iter().position(|p| p.name == port)?;
        Some((self.x, self.y + HEADER_H + (i as f64 + 0.5) * ROW_H))
    }
    fn out_anchor(&self, port: &str) -> Option<(f64, f64)> {
        let i = self.map?.outputs.iter().position(|p| p.name == port)?;
        Some((
            self.x + NODE_W,
            self.y + HEADER_H + (i as f64 + 0.5) * ROW_H,
        ))
    }
}

fn node_height(map: Option<&LawMap>) -> f64 {
    let rows = map.map_or(1, |m| m.inputs.len().max(m.outputs.len()).max(1));
    HEADER_H + rows as f64 * ROW_H + NODE_PAD
}

fn esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c => out.push(c),
        }
    }
    out
}

fn n(v: f64) -> String {
    let s = format!("{v:.1}");
    if s == "-0.0" { "0.0".to_string() } else { s }
}

fn truncate(s: &str, max: usize) -> String {
    if s.chars().count() <= max {
        s.to_string()
    } else {
        let mut t: String = s.chars().take(max.saturating_sub(1)).collect();
        t.push('…');
        t
    }
}

/// Assigns each (unique) node a layer: longest path over non-feedback wires,
/// relaxed at most `nodes` times so cycles terminate deterministically.
fn assign_layers(comp: &Composition, order: &[&NodeInstance]) -> BTreeMap<String, usize> {
    let mut layer: BTreeMap<String, usize> =
        order.iter().map(|n| (n.instance_id.clone(), 0)).collect();
    let cap = order.len().saturating_sub(1);
    for _ in 0..order.len() {
        let mut changed = false;
        for w in comp.wires.iter().filter(|w| w.feedback.is_none()) {
            let (Some(&a), Some(&b)) = (layer.get(&w.from_node), layer.get(&w.to_node)) else {
                continue;
            };
            let want = (a + 1).min(cap);
            if want > b && w.from_node != w.to_node {
                layer.insert(w.to_node.clone(), want);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    layer
}

/// Renders `comp` as a standalone SVG document. When `diff` is supplied, nodes
/// and wires are styled as preserved / added / modified and a legend is drawn.
pub fn render_svg(comp: &Composition, diff: Option<&MutationDiff>) -> String {
    // Unique nodes in authoring order (duplicates are invalid; draw the first).
    let mut order: Vec<&NodeInstance> = Vec::new();
    for node in &comp.nodes {
        if !order.iter().any(|n| n.instance_id == node.instance_id) {
            order.push(node);
        }
    }
    let index: BTreeMap<&str, usize> = order
        .iter()
        .enumerate()
        .map(|(i, n)| (n.instance_id.as_str(), i))
        .collect();
    let layer_of = assign_layers(comp, &order);
    let depth = layer_of.values().copied().max().map_or(1, |m| m + 1);

    // Order inside layers: layer 0 by authoring order, later layers by the
    // barycenter of their predecessors' ranks.
    let mut layers: Vec<Vec<&NodeInstance>> = vec![Vec::new(); depth];
    for node in &order {
        layers[layer_of[&node.instance_id]].push(node);
    }
    let mut rank: BTreeMap<&str, f64> = BTreeMap::new();
    for (l, nodes) in layers.iter_mut().enumerate() {
        if l > 0 {
            let mut keyed: Vec<(f64, usize, &NodeInstance)> = nodes
                .iter()
                .map(|node| {
                    let preds: Vec<f64> = comp
                        .wires
                        .iter()
                        .filter(|w| w.to_node == node.instance_id && w.feedback.is_none())
                        .filter_map(|w| rank.get(w.from_node.as_str()).copied())
                        .collect();
                    let bary = if preds.is_empty() {
                        f64::MAX
                    } else {
                        preds.iter().sum::<f64>() / preds.len() as f64
                    };
                    (bary, index[node.instance_id.as_str()], *node)
                })
                .collect();
            keyed.sort_by(|a, b| a.0.total_cmp(&b.0).then(a.1.cmp(&b.1)));
            *nodes = keyed.into_iter().map(|(_, _, n)| n).collect();
        }
        for (i, node) in nodes.iter().enumerate() {
            rank.insert(node.instance_id.as_str(), i as f64);
        }
    }

    let col_heights: Vec<f64> = layers
        .iter()
        .map(|nodes| {
            let total: f64 = nodes
                .iter()
                .map(|n| node_height(comp.maps.get(&n.map_id)))
                .sum();
            total + NODE_GAP * nodes.len().saturating_sub(1) as f64
        })
        .collect();
    let max_col_h = col_heights.iter().copied().fold(0.0, f64::max).max(ROW_H);
    let legend_h = if diff.is_some() { 70.0 } else { 30.0 };
    let width = MARGIN_L + depth as f64 * NODE_W + (depth as f64 - 1.0) * COL_GAP + MARGIN_R;
    let feedback_band = if comp.wires.iter().any(|w| w.feedback.is_some()) {
        60.0
    } else {
        0.0
    };
    let height = TOP + max_col_h + feedback_band + legend_h;

    let mut placed: BTreeMap<&str, Placed> = BTreeMap::new();
    for (l, nodes) in layers.iter().enumerate() {
        let x = MARGIN_L + l as f64 * (NODE_W + COL_GAP);
        let mut y = TOP + (max_col_h - col_heights[l]) / 2.0;
        for node in nodes {
            let map = comp.maps.get(&node.map_id);
            let h = node_height(map);
            placed.insert(node.instance_id.as_str(), Placed { node, map, x, y, h });
            y += h + NODE_GAP;
        }
    }

    let mut s = String::new();
    let digest = comp.content_digest();
    let title = format!("{} ({})", comp.name, comp.id);
    let _ = writeln!(
        s,
        r#"<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" role="img" aria-labelledby="wp-title" font-family="sans-serif">"#,
        w = n(width),
        h = n(height)
    );
    let _ = writeln!(s, r#"<title id="wp-title">{}</title>"#, esc(&title));
    s.push_str(concat!(
        "<defs>\n",
        r##"<marker id="wp-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M 0 0 L 10 5 L 0 10 z" fill="#4a5568"/></marker>"##,
        "\n",
        r##"<marker id="wp-arrow-added" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M 0 0 L 10 5 L 0 10 z" fill="#2f855a"/></marker>"##,
        "\n",
        r##"<marker id="wp-arrow-feedback" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M 0 0 L 10 5 L 0 10 z" fill="#c53030"/></marker>"##,
        "\n</defs>\n"
    ));
    let _ = writeln!(
        s,
        r##"<rect x="0" y="0" width="{}" height="{}" fill="#ffffff"/>"##,
        n(width),
        n(height)
    );
    let _ = writeln!(
        s,
        r##"<text x="24" y="38" font-size="20" font-weight="bold" fill="#1a202c">{}</text>"##,
        esc(&comp.name)
    );
    let mut sub = format!(
        "{} · sha256 {}… · {} nodes · {} wires · {} claims",
        comp.id,
        &digest[..12],
        order.len(),
        comp.wires.len(),
        comp.claims.len()
    );
    if !comp.parent_ids.is_empty() {
        let _ = write!(sub, " · parents: {}", comp.parent_ids.join(", "));
    }
    let _ = writeln!(
        s,
        r##"<text x="24" y="62" font-size="12" fill="#4a5568">{}</text>"##,
        esc(&sub)
    );

    // Wire labels keep clear of nodes, stubs and each other.
    let stubs = boundary_stubs(comp, &placed);
    let mut obstacles: Vec<Bbox> = placed
        .values()
        .map(|p| Bbox {
            x0: p.x,
            y0: p.y,
            x1: p.x + NODE_W,
            y1: p.y + p.h,
        })
        .collect();
    obstacles.extend(stubs.iter().flat_map(Stub::bboxes));

    // ---- wires (behind nodes) ---------------------------------------------
    let bottom = TOP + max_col_h;
    s.push_str("<g id=\"wires\" fill=\"none\">\n");
    for w in &comp.wires {
        render_wire(&mut s, comp, w, &placed, diff, bottom, &mut obstacles);
    }
    s.push_str("</g>\n");

    // ---- nodes --------------------------------------------------------------
    s.push_str("<g id=\"nodes\">\n");
    for node in &order {
        let p = &placed[node.instance_id.as_str()];
        render_node(&mut s, p, diff);
    }
    s.push_str("</g>\n");

    // ---- boundary stubs -------------------------------------------------------
    s.push_str("<g id=\"boundary\" font-size=\"12\">\n");
    for stub in &stubs {
        let _ = writeln!(
            s,
            r##"<line x1="{}" y1="{}" x2="{}" y2="{}" stroke="#718096" stroke-width="1.5" marker-end="url(#wp-arrow)"/>"##,
            n(stub.x1),
            n(stub.y),
            n(stub.x2),
            n(stub.y)
        );
        let _ = writeln!(
            s,
            r##"<text x="{}" y="{}" text-anchor="{}" fill="#2d3748">{}</text>"##,
            n(stub.text_x),
            n(stub.y + 4.0),
            stub.anchor.attr(),
            esc(stub.sym)
        );
    }
    s.push_str("</g>\n");

    if diff.is_some() {
        render_legend(&mut s, height - legend_h + 20.0);
    }
    s.push_str("</svg>\n");
    s
}

/// The boundary inputs, then the boundary outputs, of placed nodes.
fn boundary_stubs<'a>(comp: &'a Composition, placed: &BTreeMap<&str, Placed<'a>>) -> Vec<Stub<'a>> {
    let mut stubs = Vec::new();
    for r in &comp.boundary_inputs {
        let Some(p) = placed.get(r.node.as_str()) else {
            continue;
        };
        let Some((x, y)) = p.in_anchor(&r.port) else {
            continue;
        };
        let sym = p
            .map
            .and_then(|m| m.input(&r.port))
            .map_or(r.port.as_str(), |q| q.symbol.as_str());
        stubs.push(Stub {
            x1: x - STUB,
            x2: x - 5.0,
            y,
            text_x: x - STUB - 6.0,
            anchor: Anchor::End,
            sym,
        });
    }
    for r in &comp.boundary_outputs {
        let Some(p) = placed.get(r.node.as_str()) else {
            continue;
        };
        let Some((x, y)) = p.out_anchor(&r.port) else {
            continue;
        };
        let sym = p
            .map
            .and_then(|m| m.output(&r.port))
            .map_or(r.port.as_str(), |q| q.symbol.as_str());
        stubs.push(Stub {
            x1: x + 5.0,
            x2: x + STUB,
            y,
            text_x: x + STUB + 6.0,
            anchor: Anchor::Start,
            sym,
        });
    }
    stubs
}

/// Point at `t` on the cubic Bézier with control points `c`.
fn bezier(c: &[(f64, f64); 4], t: f64) -> (f64, f64) {
    let u = 1.0 - t;
    let k = [u * u * u, 3.0 * u * u * t, 3.0 * u * t * t, t * t * t];
    (
        k.iter().zip(c).map(|(k, p)| k * p.0).sum(),
        k.iter().zip(c).map(|(k, p)| k * p.1).sum(),
    )
}

/// Baseline centre for the label of the wire `curve`.
///
/// For each `t` in [`LABEL_TS`], the label is centred on the curve's point
/// at `t` and set [`LABEL_GAP`] above, then below, everything the curve
/// covers across the label's width, so it never sits on its own wire. The
/// first candidate whose box clears every obstacle wins; if none does, the
/// label sits just above the curve's midpoint.
fn place_label(curve: &[(f64, f64); 4], label: &str, obstacles: &[Bbox]) -> (f64, f64) {
    let samples: Vec<(f64, f64)> = (0..=64)
        .map(|i| bezier(curve, f64::from(i) / 64.0))
        .collect();
    let half_w = label.chars().count() as f64 * LABEL_FONT * GLYPH_W / 2.0;
    for t in LABEL_TS {
        let (cx, cy) = bezier(curve, t);
        let (lo, hi) = samples
            .iter()
            .filter(|(x, _)| (cx - half_w..=cx + half_w).contains(x))
            .fold((cy, cy), |(lo, hi), &(_, y)| (lo.min(y), hi.max(y)));
        let above = lo - LABEL_GAP - LABEL_FONT * DESCENT;
        let below = hi + LABEL_GAP + LABEL_FONT * ASCENT;
        for baseline in [above, below] {
            let b = Bbox::text(label, LABEL_FONT, cx, baseline, Anchor::Middle);
            if !obstacles.iter().any(|o| b.hits(o, LABEL_PAD)) {
                return (cx, baseline);
            }
        }
    }
    let (cx, cy) = bezier(curve, 0.5);
    (cx, cy - 6.0)
}

fn render_wire(
    s: &mut String,
    comp: &Composition,
    w: &Wire,
    placed: &BTreeMap<&str, Placed>,
    diff: Option<&MutationDiff>,
    bottom: f64,
    obstacles: &mut Vec<Bbox>,
) {
    let (Some(a), Some(b)) = (
        placed.get(w.from_node.as_str()),
        placed.get(w.to_node.as_str()),
    ) else {
        return;
    };
    let (Some((x1, y1)), Some((x2, y2))) = (a.out_anchor(&w.from_port), b.in_anchor(&w.to_port))
    else {
        return;
    };
    let added = diff.is_some_and(|d| d.wire_added(w));
    let backward = w.feedback.is_some() || x2 <= x1;
    let (c1, c2) = if backward {
        let dip = bottom + 40.0;
        ((x1 + 120.0, dip), (x2 - 120.0, dip))
    } else {
        let dx = ((x2 - x1) * 0.5).max(60.0);
        ((x1 + dx, y1), (x2 - dx, y2))
    };
    let (color, marker, dash) = if w.feedback.is_some() {
        ("#c53030", "wp-arrow-feedback", r#" stroke-dasharray="6 4""#)
    } else if added {
        ("#2f855a", "wp-arrow-added", "")
    } else {
        ("#4a5568", "wp-arrow", "")
    };
    let width = if added { "2.5" } else { "1.8" };
    let _ = writeln!(
        s,
        r#"<path d="M {} {} C {} {}, {} {}, {} {}" stroke="{color}" stroke-width="{width}"{dash} marker-end="url(#{marker})"><title>{}</title></path>"#,
        n(x1),
        n(y1),
        n(c1.0),
        n(c1.1),
        n(c2.0),
        n(c2.1),
        n(x2 - 4.0),
        n(y2),
        esc(&w.describe())
    );
    let src = comp.wire_source(w);
    let mut label = src.map_or(w.from_port.clone(), |p| p.symbol.clone());
    if let Some(unit) = src.map(|p| p.unit_label.as_str()).filter(|u| !u.is_empty()) {
        let _ = write!(label, " [{unit}]");
    }
    if let Some(k) = w.scale {
        let _ = write!(label, " ×{k}");
    }
    if let Some(fb) = &w.feedback {
        let _ = write!(label, " ⟲≤{}", fb.max_iterations);
    }
    let curve = [(x1, y1), c1, c2, (x2 - 4.0, y2)];
    let (lx, ly) = place_label(&curve, &label, obstacles);
    obstacles.push(Bbox::text(&label, LABEL_FONT, lx, ly, Anchor::Middle));
    let _ = writeln!(
        s,
        r##"<text x="{}" y="{}" font-size="11" text-anchor="middle" fill="{color}" stroke="#ffffff" stroke-width="3" paint-order="stroke">{}</text>"##,
        n(lx),
        n(ly),
        esc(&label)
    );
}

fn render_node(s: &mut String, p: &Placed, diff: Option<&MutationDiff>) {
    let status = diff.map(|d| d.node_status(&p.node.instance_id, &p.node.map_id));
    let (fill, stroke, sw, badge) = match status {
        Some(NodeStatus::Added) => ("#f0fff4", "#2f855a", "2.5", Some(("ADDED", "#2f855a"))),
        Some(NodeStatus::Modified) => ("#fffaf0", "#c05621", "2.5", Some(("MODIFIED", "#c05621"))),
        _ => ("#f7fafc", "#4a5568", "1.5", None),
    };
    let _ = writeln!(s, r#"<g id="node-{}">"#, esc(&p.node.instance_id));
    let _ = writeln!(
        s,
        r#"<rect x="{}" y="{}" width="{}" height="{}" rx="8" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"/>"#,
        n(p.x),
        n(p.y),
        n(NODE_W),
        n(p.h)
    );
    let _ = writeln!(
        s,
        r#"<line x1="{}" y1="{}" x2="{}" y2="{}" stroke="{stroke}" stroke-width="1"/>"#,
        n(p.x),
        n(p.y + HEADER_H - 4.0),
        n(p.x + NODE_W),
        n(p.y + HEADER_H - 4.0)
    );
    let label = if p.node.label.is_empty() {
        p.node.instance_id.as_str()
    } else {
        p.node.label.as_str()
    };
    let _ = writeln!(
        s,
        r##"<text x="{}" y="{}" font-size="14" font-weight="bold" fill="#1a202c">{}</text>"##,
        n(p.x + 10.0),
        n(p.y + 19.0),
        esc(&truncate(label, 24))
    );
    let sub = match p.map {
        Some(m) => format!("{} v{}: {}", m.id, m.version, m.equation),
        None => format!("unknown map {}", p.node.map_id),
    };
    let _ = writeln!(
        s,
        r##"<text x="{}" y="{}" font-size="10" fill="#4a5568">{}</text>"##,
        n(p.x + 10.0),
        n(p.y + 35.0),
        esc(&truncate(&sub, 40))
    );
    if let Some((text, color)) = badge {
        let _ = writeln!(
            s,
            r#"<text x="{}" y="{}" font-size="9" font-weight="bold" text-anchor="end" fill="{color}">{text}</text>"#,
            n(p.x + NODE_W - 8.0),
            n(p.y + 14.0)
        );
    }
    if let Some(m) = p.map {
        for port in &m.inputs {
            let Some((x, y)) = p.in_anchor(&port.name) else {
                continue;
            };
            let _ = writeln!(
                s,
                r##"<circle cx="{}" cy="{}" r="4" fill="#ffffff" stroke="{stroke}" stroke-width="1.5"><title>{}: {} [{}] ∈ {}</title></circle>"##,
                n(x),
                n(y),
                esc(&port.name),
                esc(&port.symbol),
                esc(&port.dimension.to_string()),
                esc(&port.domain.to_string())
            );
            let _ = writeln!(
                s,
                r##"<text x="{}" y="{}" font-size="12" fill="#2d3748">{}</text>"##,
                n(x + 10.0),
                n(y + 4.0),
                esc(&port_label(&port.symbol, &port.unit_label))
            );
        }
        for port in &m.outputs {
            let Some((x, y)) = p.out_anchor(&port.name) else {
                continue;
            };
            let _ = writeln!(
                s,
                r##"<circle cx="{}" cy="{}" r="4" fill="{stroke}" stroke="{stroke}" stroke-width="1.5"><title>{}: {} [{}] ∈ {}</title></circle>"##,
                n(x),
                n(y),
                esc(&port.name),
                esc(&port.symbol),
                esc(&port.dimension.to_string()),
                esc(&port.domain.to_string())
            );
            let _ = writeln!(
                s,
                r##"<text x="{}" y="{}" font-size="12" text-anchor="end" fill="#2d3748">{}</text>"##,
                n(x - 10.0),
                n(y + 4.0),
                esc(&port_label(&port.symbol, &port.unit_label))
            );
        }
    }
    s.push_str("</g>\n");
}

fn port_label(symbol: &str, unit: &str) -> String {
    if unit.is_empty() {
        symbol.to_string()
    } else {
        format!("{symbol} [{unit}]")
    }
}

fn render_legend(s: &mut String, y: f64) {
    let items = [
        ("#f7fafc", "#4a5568", "preserved"),
        ("#f0fff4", "#2f855a", "added"),
        ("#fffaf0", "#c05621", "modified"),
    ];
    s.push_str("<g id=\"legend\" font-size=\"12\" fill=\"#2d3748\">\n");
    let mut x = 24.0;
    for (fill, stroke, label) in items {
        let _ = writeln!(
            s,
            r#"<rect x="{}" y="{}" width="18" height="14" rx="3" fill="{fill}" stroke="{stroke}" stroke-width="2"/><text x="{}" y="{}">{label}</text>"#,
            n(x),
            n(y),
            n(x + 24.0),
            n(y + 12.0)
        );
        x += 120.0;
    }
    let _ = writeln!(
        s,
        r##"<line x1="{}" y1="{}" x2="{}" y2="{}" stroke="#2f855a" stroke-width="2.5"/><text x="{}" y="{}">added wire</text>"##,
        n(x),
        n(y + 7.0),
        n(x + 30.0),
        n(y + 7.0),
        n(x + 38.0),
        n(y + 12.0)
    );
    s.push_str("</g>\n");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dimension::Dimension;
    use crate::domain::DomainBound;
    use crate::graph::FeedbackSpec;
    use crate::graph::tests::{beam, law, node, port};
    use crate::mutation::{MutationOp, apply_mutation};

    #[test]
    fn renders_well_formed_deterministic_svg() {
        let svg = render_svg(&beam(), None);
        assert!(svg.starts_with("<svg xmlns=\"http://www.w3.org/2000/svg\""));
        assert!(svg.trim_end().ends_with("</svg>"));
        assert_eq!(svg, render_svg(&beam(), None), "byte-identical across runs");
        assert!(svg.contains("id=\"node-rigidity\""));
        assert!(svg.contains("id=\"node-deflection\""));
        // rigidity in layer 0 sits left of deflection in layer 1.
        assert!(svg.contains(r#"<rect x="190.0""#));
        assert!(svg.contains(r#"<rect x="590.0""#));
        assert!(!svg.contains("http://") || svg.matches("http://").count() == 1);
        assert!(!svg.contains("<script"));
        assert!(!svg.contains("@import") && !svg.contains("url(http"));
        assert!(!svg.contains("NaN"));
        assert_eq!(svg.matches("<path d=").count(), 1 + 3, "1 wire + 3 markers");
        assert!(!svg.contains("legend"));
    }

    #[test]
    fn diff_styles_added_and_modified_nodes() {
        let parent = beam();
        let op = MutationOp::SpliceNode {
            existing_wire: Wire::new("rigidity", "D", "deflection", "D"),
            node: node("scale", "scaler"),
            map: law(
                "scaler",
                vec![port(
                    "D",
                    Dimension::flexural_rigidity(),
                    DomainBound::Positive,
                )],
                vec![port(
                    "D2",
                    Dimension::flexural_rigidity(),
                    DomainBound::Positive,
                )],
            ),
            in_port: "D".into(),
            out_port: "D2".into(),
        };
        let (child, diff) = apply_mutation(&parent, &op).unwrap();
        let (child, diff2) = apply_mutation(
            &child,
            &MutationOp::UpdateDomain {
                map_id: "tip_deflection".into(),
                port_name: "L".into(),
                new_domain: DomainBound::closed(0.5, 3.0),
            },
        )
        .unwrap();
        let mut merged = diff.clone();
        merged.domain_changes = diff2.domain_changes;
        let svg = render_svg(&child, Some(&merged));
        assert!(svg.contains(">ADDED<"));
        assert!(svg.contains(">MODIFIED<"));
        assert!(svg.contains("id=\"legend\""));
        assert!(svg.contains("wp-arrow-added"));
        assert_eq!(svg, render_svg(&child, Some(&merged)));
    }

    /// The `D_eff` wire of the thermal-beam example: its midpoint label used
    /// to cover the `L` boundary stub of the next node.
    #[test]
    fn wire_labels_avoid_stubs_and_their_own_wire() {
        let curve = [
            (820.0, 217.0),
            (905.0, 217.0),
            (905.0, 269.0),
            (982.0, 269.0),
        ];
        let stub = |y, sym| Stub {
            x1: 930.0,
            x2: 985.0,
            y,
            text_x: 924.0,
            anchor: Anchor::End,
            sym,
        };
        let obstacles: Vec<Bbox> = [stub(217.0, "F"), stub(243.0, "L")]
            .iter()
            .flat_map(Stub::bboxes)
            .collect();
        let label = "D_eff [N*m^2]";
        let (mx, my) = bezier(&curve, 0.5);
        let old = Bbox::text(label, LABEL_FONT, mx, my - 6.0, Anchor::Middle);
        assert!(obstacles.iter().any(|o| old.hits(o, 0.0)), "precondition");

        let (x, y) = place_label(&curve, label, &obstacles);
        let b = Bbox::text(label, LABEL_FONT, x, y, Anchor::Middle);
        assert!(!obstacles.iter().any(|o| b.hits(o, LABEL_PAD)));
        for i in 0..=64 {
            let (px, py) = bezier(&curve, f64::from(i) / 64.0);
            let on = Bbox {
                x0: px,
                y0: py,
                x1: px,
                y1: py,
            };
            assert!(!b.hits(&on, 0.0), "label covers its wire at ({px}, {py})");
        }
        assert_eq!((x, y), place_label(&curve, label, &obstacles));

        // Nowhere to go: fall back to just above the midpoint.
        let wall = Bbox {
            x0: 0.0,
            y0: 0.0,
            x1: 2000.0,
            y1: 2000.0,
        };
        assert_eq!(place_label(&curve, label, &[wall]), (mx, my - 6.0));
    }

    #[test]
    fn escapes_text_and_survives_cycles() {
        let mut comp = beam();
        comp.name = "<b>&\"x\"</b>".into();
        comp.maps.get_mut("beam_rigidity").unwrap().inputs[1].dimension = Dimension::length();
        comp.maps.get_mut("beam_rigidity").unwrap().inputs[1].domain = DomainBound::NonNegative;
        comp.boundary_inputs.retain(|r| r.port != "I");
        let mut back = Wire::new("deflection", "delta", "rigidity", "I");
        comp.wires.push(back.clone());
        let svg = render_svg(&comp, None);
        assert!(svg.contains("&lt;b&gt;&amp;&quot;x&quot;&lt;/b&gt;"));
        assert!(!svg.contains("<b>"));
        back.feedback = Some(FeedbackSpec { max_iterations: 5 });
        comp.wires[1] = back;
        let svg = render_svg(&comp, None);
        assert!(svg.contains("stroke-dasharray"));
        assert!(svg.contains("⟲≤5"));
    }
}
