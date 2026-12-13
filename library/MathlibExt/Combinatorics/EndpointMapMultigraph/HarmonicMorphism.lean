/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Harmonic morphisms of finite endpoint multigraphs

The edge type retains the identity of every parallel edge. A vertical edge is sent to
its common image vertex; horizontal edges may reverse the stored endpoint order.
`riemann_hurwitz` proves the divisor identity, `riemann_hurwitz_genus` and `genus_bounds`
its numerical consequences. `jacobian_push_pull`, `pullJac_injective` and
`pushJac_surjective` concern the quotient of degree-zero divisors by integer firings.
-/
namespace EndpointMapMultigraph.FiniteMultigraph.Harmonic
open Finset SimpleGraph
variable {G H : FiniteMultigraph}

/-- **Loopless endpoint multigraph.** The two endpoints of each edge are distinct;
there is no restriction on parallel edge IDs.

Source: Matthew Baker and Serguei Norine, [*Harmonic morphisms and hyperelliptic graphs*, §1.1, p. 1](https://arxiv.org/pdf/0707.1309v2#page=1). -/
@[expose] public def Loopless (G : FiniteMultigraph) := ∀ e, G.end₁ e ≠ G.end₂ e

/-- **Incident edge IDs.** This executable star counts parallel edges separately and
includes each incident ID just once. It agrees with the endpoint-multigraph incidence API.

Source: Baker–Norine, [§2.1, pp. 6–7](https://arxiv.org/pdf/0707.1309v2#page=7), incident edge counts. -/
@[expose] public def star (G : FiniteMultigraph) (x : G.Vertex) : Finset G.Edge :=
  univ.filter fun e => G.end₁ e = x ∨ G.end₂ e = x

/-- **Agreement with the library’s incidence set.** The local star is precisely the
set of incident edges in the full edge set of the given multigraph.

Source: Baker–Norine, [§2.1, p. 7](https://arxiv.org/pdf/0707.1309v2#page=7); this identification is with the existing endpoint model. -/
public theorem star_eq_incident (x : G.Vertex) : star G x = incident G.end₁ G.end₂ x univ := by
  ext; simp [star, incident]

/-- **Valence agrees with the library degree.** On loopless graphs the real-valued
endpoint degree is exactly the natural cardinality of the star, retaining every parallel
edge. No rounding or passage to the underlying simple graph is involved.

Source: Baker–Norine, [§1.1, p. 1](https://arxiv.org/pdf/0707.1309v2#page=1), graph degree; the bridge to the endpoint API is derived here. -/
public theorem degree_eq_star (lg : Loopless G) (x : G.Vertex) : G.degree x = (star G x).card := by
  unfold degree weightedDegree star; rw [card_filter, Nat.cast_sum]; apply sum_congr rfl; intro e _
  have ne := lg e; simp only [loopOnceWeight, ite_eq_right ne, one_mul]; split_ifs <;> simp_all

private lemma at_star {x : G.Vertex} {e : G.Edge} : e ∈ star G x ↔ G.end₁ e = x ∨ G.end₂ e = x := by
  simp [star]
private def other (G : FiniteMultigraph) (e : G.Edge) (x : G.Vertex) :=
  if G.end₁ e = x then G.end₂ e else G.end₁ e

private lemma ends_sum {R : Type*} [AddCommMonoid R] (loop : Loopless G) (e : G.Edge)
    (f : G.Vertex → R) :
    (∑ x, if e ∈ star G x then f x else 0) = f (G.end₁ e) + f (G.end₂ e) := by
  have one (x : G.Vertex) : (if e ∈ star G x then f x else 0) =
      (if G.end₁ e = x then f x else 0) + (if G.end₂ e = x then f x else 0) := by
    have ne := loop e; simp only [at_star]; split_ifs <;> simp_all
  simp_rw [one]; rw [sum_add_distrib]; simp

/-- **A graph morphism allowing contractions.** Vertex images and edge images are
specified separately. `none` means the edge collapses; `some f` means it maps onto the
particular target edge `f`, in either endpoint order.

Source: Baker–Norine, [§2.1, p. 6](https://arxiv.org/pdf/0707.1309v2#page=6), morphisms of multigraphs. -/
public structure Morphism (G H : FiniteMultigraph) where
  /-- **Construct an endpoint morphism.** Supply the vertex function, optional edge
  images and their incidence-compatibility proof. Harmonicity is a separate test.

Source: Baker–Norine, [§2.1, p. 6](https://arxiv.org/pdf/0707.1309v2#page=6). -/
  mk ::
  /-- **Vertex map.** Every source vertex has a target vertex.

Source: Baker–Norine, [§2.1, p. 6](https://arxiv.org/pdf/0707.1309v2#page=6). -/
  vertex : G.Vertex → H.Vertex
  /-- **Edge image.** Each source edge has either a target edge ID or a contracted image.

Source: Baker–Norine, [§2.1, pp. 6–7](https://arxiv.org/pdf/0707.1309v2#page=6). -/
  edge : G.Edge → Option H.Edge
  /-- **Incidence compatibility.** A collapsed edge has equal endpoint images. An edge
  mapped to an edge preserves its endpoints up to reversal.

Source: Baker–Norine, [§2.1, p. 6](https://arxiv.org/pdf/0707.1309v2#page=6). -/
  respects : ∀ e, match edge e with
    | none => vertex (G.end₁ e) = vertex (G.end₂ e)
    | some f => (vertex (G.end₁ e) = H.end₁ f ∧ vertex (G.end₂ e) = H.end₂ f) ∨
                (vertex (G.end₁ e) = H.end₂ f ∧ vertex (G.end₂ e) = H.end₁ f)

variable (φ : Morphism G H)

/-- **Number of local preimages.** Count the edges at `x` with a prescribed image:
`none` selects its vertical edges and `some f` the lifts of a single target edge ID.

Source: Baker–Norine, [§2.1, p. 7](https://arxiv.org/pdf/0707.1309v2#page=7), horizontal and vertical multiplicities. -/
@[expose] public def countAt (x : G.Vertex) (f : Option H.Edge) : ℕ :=
  ((star G x).filter fun e => φ.edge e = f).card

/-- **Horizontal multiplicity.** On a harmonic morphism every incident target edge has
the same lift count. Use their maximum as a computable candidate, zero at an isolated
target vertex. This does not assume that the morphism is non-degenerate.

Source: Baker–Norine, [§2.1, p. 7](https://arxiv.org/pdf/0707.1309v2#page=7), including the one-vertex convention. -/
@[expose] public def horizontal (x : G.Vertex) :=
  (star H (φ.vertex x)).sup fun f => countAt φ x (some f)

/-- **Harmonicity at every vertex.** Each edge incident to the image has exactly the
common local lift count. Testing against each edge ID rather than each neighbor distinguishes
parallel edges in the target.

Source: Baker–Norine, [§2.1, pp. 6–7](https://arxiv.org/pdf/0707.1309v2#page=7), horizontal conformality. -/
@[expose] public def IsHarmonic :=
  ∀ x, ∀ f ∈ star H (φ.vertex x), countAt φ x (some f) = horizontal φ x

/-- **Choice-free local criterion.** Harmonicity is equivalent to equality of the counts
for any two incident target edges, including the vacuous empty-star case.

Source: Baker–Norine, [§2.1, p. 6](https://arxiv.org/pdf/0707.1309v2#page=6). -/
public theorem harmonic_iff :
    IsHarmonic φ ↔ ∀ x, ∀ f ∈ star H (φ.vertex x), ∀ g ∈ star H (φ.vertex x),
    countAt φ x (some f) = countAt φ x (some g) := by
  constructor
  · intro h x f hf g hg; rw [h x f hf, h x g hg]
  · intro h x f hf; apply le_antisymm (Finset.le_sup hf)
    exact Finset.sup_le fun g hg => (h x g hg f hf).le

private lemma mapped {x : G.Vertex} {e : G.Edge} {f : H.Edge} (inc : e ∈ star G x)
    (eq : φ.edge e = some f) :
    f ∈ star H (φ.vertex x) := by
  have h := φ.respects e; rw [eq] at h; rw [at_star]; rcases at_star.mp inc with rfl | rfl <;> grind

private lemma off_count (x : G.Vertex) (f : H.Edge) (h : f ∉ star H (φ.vertex x)) :
    countAt φ x (some f) = 0 := by
  rw [countAt, card_eq_zero, filter_eq_empty_iff]; exact fun e m eq => h (mapped φ m eq)

private lemma grouped {A B R : Type*} [Fintype B] [DecidableEq B] [AddCommMonoid R]
    (S : Finset A) (q : A → B) (w : B → R) :
    (∑ e ∈ S, w (q e)) = ∑ b, (S.filter (fun e => q e = b)).card • w b := by
  have aux (b : B) : (S.filter (fun e => q e = b)).card • w b =
      ∑ e ∈ S, if q e = b then w b else 0 := by rw [← sum_filter]; simp
  simp_rw [aux]; rw [sum_comm]; simp

private lemma star_sum {R : Type*} [AddCommMonoid R] (harm : IsHarmonic φ) (x : G.Vertex)
    (w : Option H.Edge → R) :
    (∑ e ∈ star G x, w (φ.edge e)) = countAt φ x none • w none +
      horizontal φ x • ∑ f ∈ star H (φ.vertex x), w (some f) := by
  rw [grouped (star G x) φ.edge w, Fintype.sum_option]; change _ + ∑ f, countAt φ x (some f) • _ = _
  congr 1; rw [Finset.smul_sum]
  apply Eq.trans _ (Finset.sum_filter
    (p := fun f => H.end₁ f = φ.vertex x ∨ H.end₂ f = φ.vertex x) ..).symm
  apply sum_congr rfl; intro f _; by_cases mem : f ∈ star H (φ.vertex x)
  · rw [harm x f mem, ite_eq_left (at_star.mp mem)]
  · rw [off_count φ x f mem, zero_smul, ite_eq_right (fun h => mem (at_star.mpr h))]

/-- **Local degree formula for a harmonic morphism.** Source valence is the horizontal
multiplicity times target valence plus the number of incident contracted edges. It counts
edge IDs, not distinct adjacent vertices.

Source: Baker–Norine, [§2.1, equation (2.2), p. 7](https://arxiv.org/pdf/0707.1309v2#page=7). -/
public theorem local_degree (harm : IsHarmonic φ) (x : G.Vertex) :
    (star G x).card = horizontal φ x * (star H (φ.vertex x)).card + countAt φ x none := by
  simpa [Nat.mul_comm, add_comm] using star_sum φ harm x (fun _ => (1 : ℕ))

/-- **Degree over a target vertex.** Add the horizontal multiplicities of all vertices
above `y`, including a zero contribution from any degenerate preimage.

Source: Baker–Norine, [§2.1, Lemma 2.6, p. 8](https://arxiv.org/pdf/0707.1309v2#page=8). -/
@[expose] public def overVertex (y : H.Vertex) := ∑ x, if φ.vertex x = y then horizontal φ x else 0

/-- **Degree over a target edge.** Count its actual source edge preimages, counting
parallel source edges separately and ignoring contracted edges.

Source: Baker–Norine, [§2.1, equation (2.3), p. 7](https://arxiv.org/pdf/0707.1309v2#page=7). -/
@[expose] public def overEdge (f : H.Edge) := (univ.filter fun e => φ.edge e = some f).card

/-- **Edge and vertex fibers of a harmonic morphism of loopless multigraphs.** For a
target edge `f` incident to `y`, the number of its lifts is the sum of the horizontal
multiplicities over `y`. Each lift has exactly one endpoint over `y`; connectivity is not needed.

Source: Baker–Norine, [§2.1, Lemmas 2.4 and 2.6, pp. 7–8](https://arxiv.org/pdf/0707.1309v2#page=7). -/
public theorem vertex_eq_edge (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (y : H.Vertex) (f : H.Edge) (fy : f ∈ star H y) : overVertex φ y = overEdge φ f := by
  let w (x : G.Vertex) : ℕ := if φ.vertex x = y then 1 else 0
  have term (x : G.Vertex) : (if φ.vertex x = y then horizontal φ x else 0) =
      ∑ e, if φ.edge e = some f then (if e ∈ star G x then w x else 0) else 0 := by
    by_cases eq : φ.vertex x = y
    · rw [ite_eq_left eq, ← harm x f (eq.symm ▸ fy), countAt, card_filter]
      conv_lhs => rw [star, sum_filter]
      apply sum_congr rfl; intro e _; simp only [w, ite_eq_left eq, at_star]; split_ifs <;> rfl
    · simp [eq, w]
  unfold overVertex; simp_rw [term]; rw [sum_comm, overEdge, card_filter]
  apply sum_congr rfl; intro e _
  by_cases eq : φ.edge e = some f
  · simp only [eq, ite_true]; rw [ends_sum lg e w]; have h := φ.respects e; rw [eq] at h
    have ne := lh f; have side := at_star.mp fy; dsimp [w]; split_ifs <;> grind
  · simp [eq]

/-- **Global degree of the morphism.** Take the maximum of the weighted vertex fibers;
for a harmonic morphism to a connected loopless target they are all equal. An isolated
one-vertex target has degree zero by the convention for horizontal multiplicity.

Source: Baker–Norine, [§2.1, Lemmas 2.4 and 2.6, pp. 7–8](https://arxiv.org/pdf/0707.1309v2#page=7). -/
@[expose] public def mapDegree := univ.sup (overVertex φ)

private lemma along_edge (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ) {u v : H.Vertex}
    (adj : (underlyingGraph H.end₁ H.end₂).Adj u v) : overVertex φ u = overVertex φ v := by
  obtain ⟨_, f, h⟩ := (underlyingGraph_adj ..).mp adj
  have hu : f ∈ star H u := at_star.mpr (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> tauto)
  have hv : f ∈ star H v := at_star.mpr (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> tauto)
  exact (vertex_eq_edge φ lg lh harm u f hu).trans (vertex_eq_edge φ lg lh harm v f hv).symm

/-- **Constancy of weighted fibers.** For a harmonic morphism of loopless multigraphs
with a connected target, the horizontal multiplicities above each target vertex sum to
the same global degree. The underlying
simple graph is used only for reachability, never for counting preimages.

Source: Baker–Norine, [§2.1, Lemmas 2.4 and 2.6, pp. 7–8](https://arxiv.org/pdf/0707.1309v2#page=8). -/
public theorem fiber_degree (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (conn : (underlyingGraph H.end₁ H.end₂).Preconnected) (v : H.Vertex) :
    overVertex φ v = mapDegree φ := by
  apply le_antisymm (Finset.le_sup (mem_univ v)); apply Finset.sup_le; intro y _
  obtain ⟨p⟩ := conn y v
  have eq {y z : H.Vertex} (q : (underlyingGraph H.end₁ H.end₂).Walk y z) :
      overVertex φ y = overVertex φ z := by
    induction q with
    | nil => rfl
    | cons e _ ih => exact (along_edge φ lg lh harm e).trans ih
  exact (eq p).le

/-- **Constancy of edge fibers.** For a harmonic morphism of loopless multigraphs
with connected target, each target edge has exactly the global degree many lifts.

Source: Baker–Norine, [§2.1, Lemma 2.4, p. 7](https://arxiv.org/pdf/0707.1309v2#page=7). -/
public theorem edge_degree (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (conn : (underlyingGraph H.end₁ H.end₂).Preconnected) (f : H.Edge) :
    overEdge φ f = mapDegree φ :=
  (vertex_eq_edge φ lg lh harm _ f (at_star.mpr (Or.inl rfl))).symm.trans
    (fiber_degree φ lg lh harm conn _)

/-- **Integer divisors.** A divisor gives an arbitrary integer coefficient at each
vertex, not only a nonnegative chip count.

Source: Baker–Norine, [§1.3, p. 4](https://arxiv.org/pdf/0707.1309v2#page=4). -/
public abbrev Divisor (G : FiniteMultigraph) := G.Vertex → ℤ

/-- **Total degree of an integer divisor.** Sum all vertex coefficients.

Source: Baker–Norine, [§1.3, p. 4](https://arxiv.org/pdf/0707.1309v2#page=4). -/
@[expose] public def total (G : FiniteMultigraph) : Divisor G →ₗ[ℤ] ℤ where
  toFun D := ∑ x, D x
  map_add' _ _ := sum_add_distrib
  map_smul' c D := by simp [Finset.mul_sum]

/-- **Push-forward of a divisor.** Add its coefficients in each vertex fiber without
multiplicity weights.

Source: Baker–Norine, [§2.3, equation (2.11), p. 10](https://arxiv.org/pdf/0707.1309v2#page=10). -/
@[expose] public def push : Divisor G →ₗ[ℤ] Divisor H where
  toFun D y := ∑ x ∈ univ.filter (fun x => φ.vertex x = y), D x
  map_add' D E := by funext y; exact sum_add_distrib
  map_smul' c D := by funext y; simp [Finset.mul_sum]

/-- **Pullback of a divisor.** A target coefficient at `φ(x)` is multiplied by the
horizontal multiplicity at `x`. Contracted edges do not supply additional pullback weight.

Source: Baker–Norine, [§2.3, equation (2.12), p. 10](https://arxiv.org/pdf/0707.1309v2#page=10). -/
@[expose] public def pull : Divisor H →ₗ[ℤ] Divisor G where
  toFun D x := (horizontal φ x : ℤ) * D (φ.vertex x)
  map_add' D E := by funext x; exact mul_add ..
  map_smul' c D := by funext x; exact mul_left_comm ..

/-- **Push-forward preserves divisor degree.** Summing a divisor by its vertex fibers
does not alter its total, including when the vertex map is not surjective.

Source: Baker–Norine, [§2.3, equation (2.11), p. 10](https://arxiv.org/pdf/0707.1309v2#page=10). -/
public theorem total_push (D : Divisor G) : total H (push φ D) = total G D := by
  change (∑ y, ∑ x ∈ univ.filter (fun x => φ.vertex x = y), D x) = ∑ x, D x
  simp only [sum_filter]; rw [sum_comm]; simp

/-- **Push after pull on divisors.** For a harmonic morphism of loopless multigraphs
with connected target, the composite multiplies every target divisor by the morphism degree.

Source: Baker–Norine, [§4.1, Lemma 4.1, p. 12](https://arxiv.org/pdf/0707.1309v2#page=12). -/
public theorem push_pull (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (conn : (underlyingGraph H.end₁ H.end₂).Preconnected) (D : Divisor H) :
    push φ (pull φ D) = (mapDegree φ : ℤ) • D := by
  funext y; rw [← fiber_degree φ lg lh harm conn y]
  change (∑ x ∈ univ.filter (fun x => φ.vertex x = y), (horizontal φ x : ℤ) * D (φ.vertex x)) =
    (overVertex φ y : ℤ) * D y
  rw [sum_filter, overVertex, Nat.cast_sum, Finset.sum_mul]
  apply sum_congr rfl; intro x _; split_ifs with eq <;> simp [*]

/-- **Degree of a pulled-back divisor.** For a harmonic morphism of loopless multigraphs
with connected target, the total of the pullback is the morphism degree times the
original total. Different target components need not have the same fiber degree.

Source: Baker–Norine, [§2.3, Lemma 2.13, p. 10](https://arxiv.org/pdf/0707.1309v2#page=10). -/
public theorem total_pull (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (conn : (underlyingGraph H.end₁ H.end₂).Preconnected) (D : Divisor H) :
    total G (pull φ D) = (mapDegree φ : ℤ) * total H D := by
  rw [← total_push φ, push_pull φ lg lh harm conn, map_smul]; rfl

/-- **Graph genus in the Riemann–Hurwitz formula.** Use `|E|−|V|+1` in the integers;
for a connected graph this is its genus. Working in the integers avoids truncated subtraction.

Source: Baker–Norine, [§1.1, p. 1](https://arxiv.org/pdf/0707.1309v2#page=1). -/
@[expose] public def genus (G : FiniteMultigraph) : ℤ :=
  (Fintype.card G.Edge : ℤ) - Fintype.card G.Vertex + 1

/-- **Canonical graph divisor.** At `x` its coefficient is the valence minus two.

Source: Baker–Norine, [§2.3, Theorem 2.14(1), p. 10](https://arxiv.org/pdf/0707.1309v2#page=10). -/
@[expose] public def canonical (G : FiniteMultigraph) : Divisor G :=
  fun x => (star G x).card - (2 : ℤ)

/-- **Ramification divisor.** Both the horizontal excess and the number of contracted
incident edges contribute. The coefficient is signed and can be negative at a vertical leaf.

Source: Baker–Norine, [§2.3, Theorem 2.14, equation (2.15), p. 10](https://arxiv.org/pdf/0707.1309v2#page=10). -/
@[expose] public def ramification : Divisor G :=
  fun x => 2 * (horizontal φ x : ℤ) - 2 + countAt φ x none

private lemma handshake (lg : Loopless G) : ∑ x, (star G x).card = 2 * Fintype.card G.Edge := by
  have one (x : G.Vertex) : (star G x).card = ∑ e, if e ∈ star G x then 1 else 0 := by
    rw [← card_filter]; congr; ext; simp
  simp_rw [one]; rw [sum_comm]; simp_rw [ends_sum lg _ (fun _ => (1 : ℕ))]; simp [Nat.mul_comm]

/-- **Degree of the canonical divisor.** For a loopless multigraph, double-counting edge incidences
gives `2g−2`.

Source: Baker–Norine, [§2.3, Theorem 2.14, p. 10](https://arxiv.org/pdf/0707.1309v2#page=10), the canonical divisor degree. -/
public theorem total_canonical (lg : Loopless G) : total G (canonical G) = 2 * genus G - 2 := by
  change (∑ x, ((star G x).card - (2 : ℤ))) = _
  simp only [sum_sub_distrib, ← Nat.cast_sum, handshake lg, Nat.cast_mul,
    Nat.cast_ofNat, sum_const, card_univ, nsmul_eq_mul, genus]; ring

/-- **Riemann–Hurwitz as equality of divisors.** For a harmonic morphism, the source
canonical divisor is the pullback of the target canonical divisor plus ramification.
At each vertex the correction is $2m-2+v$, where $m$ is the horizontal multiplicity
and $v$ counts incident contracted edges. The formula allows $m=0$.

Source: Baker–Norine, [§2.3, Theorem 2.14(1), p. 10](https://arxiv.org/pdf/0707.1309v2#page=10). -/
public theorem riemann_hurwitz (harm : IsHarmonic φ) :
    canonical G = pull φ (canonical H) + ramification φ := by
  funext x
  change ((star G x).card : ℤ) - 2 = (horizontal φ x : ℤ) * ((star H (φ.vertex x)).card - 2) + _
  rw [local_degree φ harm x]; simp [ramification]; ring

/-- **Riemann–Hurwitz genus formula.** For a harmonic morphism of loopless multigraphs
with connected target, $2g(G)-2=d(2g(H)-2)+\sum_x R(x)$, where $d$ is the map degree.
Here $g(G)=|E(G)|-|V(G)|+1$; it is the cycle rank when the source is connected.

Source: Baker–Norine, [§2.3, Theorem 2.14(2), equation (2.16), p. 10](https://arxiv.org/pdf/0707.1309v2#page=10). -/
public theorem riemann_hurwitz_genus (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (conn : (underlyingGraph H.end₁ H.end₂).Preconnected) :
    2 * genus G - 2 = (mapDegree φ : ℤ) * (2 * genus H - 2) + ∑ x, ramification φ x := by
  rw [← total_canonical lg, riemann_hurwitz φ harm, map_add, total_pull φ lg lh harm conn,
    total_canonical lh]; rfl

/-- **Integer graph Laplacian.** At each vertex, sum its potential minus the potential
at the other end of every incident edge. This counts parallel edges separately. The
result is the principal divisor of the integer potential.

Source: Baker–Norine, [§1.3, p. 4 and §4.1, Proposition 4.2, p. 12](https://arxiv.org/pdf/0707.1309v2#page=4). -/
public def lap (G : FiniteMultigraph) : Divisor G →ₗ[ℤ] Divisor G where
  toFun f x := ∑ e ∈ star G x, (f x - f (other G e x))
  map_add' f g := by
    funext x; simp only [Pi.add_apply, ← sum_add_distrib]; apply sum_congr rfl; intros; ring
  map_smul' c f := by funext x; simp [Finset.mul_sum, mul_sub, mul_left_comm]

private def pair (G : FiniteMultigraph) (a b : Divisor G) := ∑ x, a x * b x
private lemma pair_comm (a b : Divisor G) : pair G a b = pair G b a := by simp only [pair, mul_comm]
private lemma energy (lg : Loopless G) (a b : Divisor G) : pair G a (lap G b) =
    ∑ e, (a (G.end₁ e) - a (G.end₂ e)) * (b (G.end₁ e) - b (G.end₂ e)) := by
  change (∑ x, a x * ∑ e ∈ star G x, (b x - b (other G e x))) = _
  have inner (x : G.Vertex) : a x * ∑ e ∈ star G x, (b x - b (other G e x)) =
      ∑ e, if e ∈ star G x then a x * (b x - b (other G e x)) else 0 := by
    rw [Finset.mul_sum, ← sum_filter]; congr; ext; simp
  simp_rw [inner]; rw [sum_comm]; apply sum_congr rfl; intro e _
  rw [ends_sum lg e (fun x => a x * (b x - b (other G e x)))]
  simp only [other, ite_eq_right (lg e), ite_true]; ring
private lemma self_adj (lg : Loopless G) (a b : Divisor G) :
    pair G a (lap G b) = pair G b (lap G a) := by
  rw [energy lg, energy lg]; apply sum_congr rfl; intros; exact mul_comm ..

/-- **Principal divisors have degree zero.** The two contributions of each edge cancel
in the sum over vertices.

Source: Baker–Norine, [§1.3, p. 4](https://arxiv.org/pdf/0707.1309v2#page=4). -/
public theorem total_lap (lg : Loopless G) (f : Divisor G) : total G (lap G f) = 0 := by
  have h := energy lg (fun _ => 1) f; simpa [total, pair] using h

private lemma other_map {e : G.Edge} {x : G.Vertex} {f : H.Edge} (lh : Loopless H)
    (inc : e ∈ star G x) (eq : φ.edge e = some f) :
    φ.vertex (other G e x) = other H f (φ.vertex x) := by
  have compat := φ.respects e; rw [eq] at compat; have ne := lh f
  rcases at_star.mp inc with rfl | rfl <;> dsimp [other] <;> split_ifs <;> grind
private lemma other_vertical {e : G.Edge} {x : G.Vertex} (inc : e ∈ star G x)
    (eq : φ.edge e = none) :
    φ.vertex (other G e x) = φ.vertex x := by
  have compat := φ.respects e; rw [eq] at compat
  rcases at_star.mp inc with rfl | rfl <;> dsimp [other] <;> split_ifs <;> grind

/-- **Pullback commutes with passage to principal divisors.** For a harmonic morphism
with loopless target, pullback of a potential is ordinary composition. Its source
Laplacian is the multiplicity-weighted pullback of the target Laplacian. Contracted edges
have zero potential difference.

Source: Baker–Norine, [§4.1, Proposition 4.2, equation (4.4), p. 12](https://arxiv.org/pdf/0707.1309v2#page=12). -/
public theorem lap_comp (lh : Loopless H) (harm : IsHarmonic φ) (f : Divisor H) :
    lap G (f ∘ φ.vertex) = pull φ (lap H f) := by
  funext x
  let w : Option H.Edge → ℤ := Option.elim' 0 fun e => f (φ.vertex x) - f (other H e (φ.vertex x))
  change (∑ e ∈ star G x, (f (φ.vertex x) - f (φ.vertex (other G e x)))) = _
  calc _ = ∑ e ∈ star G x, w (φ.edge e) := by
         apply sum_congr rfl; intro e m; cases eq : φ.edge e with
         | none => rw [other_vertical φ m eq]; exact sub_self _
         | some g => rw [other_map φ lh m eq]; rfl
       _ = _ := by rw [star_sum φ harm x]; simp [w, pull, lap]

/-- **Weighted push-forward of a potential.** Sum the potential times the horizontal
multiplicity over each vertex fiber. This is not the unweighted push-forward of a divisor.

Source: Baker–Norine, [§4.1, preceding Proposition 4.2, p. 12](https://arxiv.org/pdf/0707.1309v2#page=12). -/
public def tracePotential (f : Divisor G) : Divisor H :=
  push φ (fun x => (horizontal φ x : ℤ) * f x)

private lemma pair_push (f : Divisor H) (D : Divisor G) :
    pair H f (push φ D) = pair G (f ∘ φ.vertex) D := by
  change (∑ y, f y * ∑ x ∈ univ.filter (fun x => φ.vertex x = y), D x) = _
  simp_rw [Finset.mul_sum, sum_filter]; rw [sum_comm]; simp [pair]
private lemma pair_pull (f : Divisor G) (D : Divisor H) :
    pair G f (pull φ D) = pair H (tracePotential φ f) D := by
  rw [pair_comm (G := H), tracePotential, pair_push]
  apply sum_congr rfl; intro x _; simp [pull]; ring

/-- **Push-forward commutes with passage to principal divisors.** For a harmonic morphism
of loopless multigraphs, pushing the source Laplacian forward gives the target Laplacian
of the weighted potential trace. The proof
uses the preceding pullback identity and the symmetric edge-energy formula.

Source: Baker–Norine, [§4.1, Proposition 4.2, equation (4.3), pp. 12–13](https://arxiv.org/pdf/0707.1309v2#page=12). -/
public theorem push_lap (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ) (f : Divisor G) :
    push φ (lap G f) = lap H (tracePotential φ f) := by
  have test (z : Divisor H) :
      pair H z (push φ (lap G f)) = pair H z (lap H (tracePotential φ f)) := by
    rw [pair_push, self_adj lg, lap_comp φ lh harm, pair_pull, ← self_adj lh, pair_comm]
  funext y; simpa [pair, ite_mul] using test (fun z => if z = y then 1 else 0)

/-- **Degree-zero divisor lattice.** This is the integer kernel of the sum of the
coefficients, rather than all divisors modulo firing.

Source: Baker–Norine, [§1.3, p. 4](https://arxiv.org/pdf/0707.1309v2#page=4). -/
public def zeroDiv (G : FiniteMultigraph) := LinearMap.ker (total G)

/-- **Principal degree-zero divisors.** Inside the degree-zero lattice take the image of
the integer Laplacian, so equivalence is by genuine integer chip-firings.

Source: Baker–Norine, [§1.3, p. 4](https://arxiv.org/pdf/0707.1309v2#page=4). -/
public def principal (G : FiniteMultigraph) (lg : Loopless G) : Submodule ℤ (zeroDiv G) :=
  LinearMap.range ((lap G).codRestrict (zeroDiv G) (fun f => total_lap lg f))

/-- **Jacobian of the loopless multigraph.** Quotient the degree-zero divisors by the
principal divisors. The presentation does not choose a sink or delete any vertex row.

Source: Baker–Norine, [§1.3, pp. 4–5](https://arxiv.org/pdf/0707.1309v2#page=5). -/
public abbrev Jacobian (G : FiniteMultigraph) (lg : Loopless G) := (zeroDiv G) ⧸ principal G lg

private def pushZero : zeroDiv G →ₗ[ℤ] zeroDiv H :=
  ((push φ).comp (zeroDiv G).subtype).codRestrict _ (fun D => (total_push φ D.val).trans D.prop)
private def pullZero (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (conn : (underlyingGraph H.end₁ H.end₂).Preconnected) : zeroDiv H →ₗ[ℤ] zeroDiv G :=
  ((pull φ).comp (zeroDiv H).subtype).codRestrict _ (fun D => by
    change total G (pull φ D.val) = 0; rw [total_pull φ lg lh harm conn, D.prop, mul_zero])

/-- **Induced push-forward on Jacobians.** For a harmonic morphism between loopless multigraphs,
send a class to the class of its push-forward. The principal-divisor identity ensures this does not
depend on the representative.

Source: Baker–Norine, [§4.1, Corollary 4.9 and following discussion, pp. 13–14](https://arxiv.org/pdf/0707.1309v2#page=14). -/
public def pushJac (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ) :
    Jacobian G lg →ₗ[ℤ] Jacobian H lh := (principal G lg).mapQ (principal H lh) (pushZero φ) (by
  rintro _ ⟨f, rfl⟩; exact ⟨tracePotential φ f, Subtype.ext (push_lap φ lg lh harm f).symm⟩)

/-- **Induced pullback on Jacobians.** For a harmonic morphism between loopless
multigraphs with connected target, send a degree-zero class to the class of its weighted
pullback on the source. Both total-degree scaling and preservation of
principal divisors enter this construction.

Source: Baker–Norine, [§4.1, Corollary 4.9 and following discussion, pp. 13–14](https://arxiv.org/pdf/0707.1309v2#page=14). -/
public def pullJac (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (conn : (underlyingGraph H.end₁ H.end₂).Preconnected) : Jacobian H lh →ₗ[ℤ] Jacobian G lg :=
  (principal H lh).mapQ (principal G lg) (pullZero φ lg lh harm conn) (by
    rintro _ ⟨f, rfl⟩; exact ⟨f ∘ φ.vertex, Subtype.ext (lap_comp φ lh harm f)⟩)

/-- **Push after pull on Jacobian classes.** For a harmonic morphism of loopless
multigraphs with connected target, pushing a pulled-back class forward multiplies that
class by the global map degree.

Source: Baker–Norine, [§4.1, Lemma 4.1 and Corollary 4.9, pp. 12–14](https://arxiv.org/pdf/0707.1309v2#page=12). -/
public theorem jacobian_push_pull (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (conn : (underlyingGraph H.end₁ H.end₂).Preconnected) (a : Jacobian H lh) :
    pushJac φ lg lh harm (pullJac φ lg lh harm conn a) = (mapDegree φ : ℤ) • a := by
  induction a using Submodule.Quotient.induction_on with
  | _ D =>
    change (principal H lh).mkQ (pushZero φ (pullZero φ lg lh harm conn D)) =
      (mapDegree φ : ℤ) • (principal H lh).mkQ D
    rw [← (principal H lh).mkQ.map_smul]
    exact congrArg (principal H lh).mkQ (Subtype.ext (push_pull φ lg lh harm conn D.val))

private lemma positive_fiber (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (conn : (underlyingGraph H.end₁ H.end₂).Preconnected) (pos : 0 < mapDegree φ) (y : H.Vertex) :
    ∃ x, φ.vertex x = y ∧ 0 < horizontal φ x := by
  by_contra! no; have z : overVertex φ y = 0 := by
    apply sum_eq_zero; intro x _; split_ifs with eq
    · exact Nat.le_zero.mp (no x eq)
    · rfl
  rw [fiber_degree φ lg lh harm conn] at z; omega

private lemma zero_implies_vertical {x : G.Vertex} (z : horizontal φ x = 0)
    {e : G.Edge} (inc : e ∈ star G x) : φ.edge e = none := by
  cases eq : φ.edge e with
  | none => rfl
  | some f =>
    have le : countAt φ x (some f) ≤ horizontal φ x :=
      Finset.le_sup (f := fun f => countAt φ x (some f)) (mapped φ inc eq)
    have pos : 0 < countAt φ x (some f) := card_pos.mpr ⟨e, mem_filter.mpr ⟨inc, eq⟩⟩
    omega

-- To pay for a zero-horizontal vertex, assign it the first edge of a shortest path
-- to a positive root. No two vertices can select the same edge: an equality at
-- opposite ends would strictly decrease distance in both directions.
private lemma root_edges (conn : (underlyingGraph G.end₁ G.end₂).Preconnected) (r : G.Vertex) :
    ∃ e : G.Vertex → Option G.Edge, (∀ v, v ≠ r → ∃ i ∈ star G v, e v = some i) ∧
      ∀ v w, v ≠ r → w ≠ r → e v = e w → v = w := by
  classical
  let U := underlyingGraph G.end₁ G.end₂
  have step (v : G.Vertex) (ne : v ≠ r) : ∃ w, U.Adj v w ∧ U.dist w r + 1 = U.dist v r := by
    have reach : U.Reachable v r := conn v r
    obtain ⟨q, _, len⟩ := reach.exists_path_of_dist
    cases q with
    | nil => contradiction
    | @cons _ w _ h q =>
      refine ⟨w, h, ?_⟩; have a := dist_le q; have b := h.reachable.dist_triangle_left r
      rw [dist_eq_one_iff_adj.mpr h] at b; rw [Walk.length_cons] at len; omega
  have pick (v : G.Vertex) (ne : v ≠ r) :
    ∃ e, e ∈ star G v ∧ U.dist (other G e v) r < U.dist v r := by
    obtain ⟨w, adj, eq⟩ := step v ne; obtain ⟨diff, i, ends⟩ := (underlyingGraph_adj ..).mp adj
    refine ⟨i, at_star.mpr (by grind), ?_⟩
    have : other G i v = w := by unfold other; split_ifs <;> grind
    rw [this]; omega
  let p (v : G.Vertex) := if ne : v ≠ r then some ((pick v ne).choose) else none
  refine ⟨p, fun v ne => ⟨_, (pick v ne).choose_spec.1, by simp [p, ne]⟩, ?_⟩
  intro v w hv hw eq; simp only [p, dite_eq_left hv, dite_eq_left hw, Option.some.injEq] at eq
  have av := at_star.mp (pick v hv).choose_spec.1; have aw := at_star.mp (pick w hw).choose_spec.1
  have dv := (pick v hv).choose_spec.2; have dw := (pick w hw).choose_spec.2
  rw [← eq] at aw dw
  generalize (pick v hv).choose = i at av aw dv dw
  by_contra ne
  have ov : other G i v = w := by unfold other; split_ifs <;> grind only
  have ow : other G i w = v := by unfold other; split_ifs <;> grind only
  rw [ov] at dv; rw [ow] at dw; omega

/-- **Nonnegative total ramification for positive degree.** A contracted leaf can have
negative ramification, so this is a global assertion, not coefficientwise effectivity.
Each zero-horizontal vertex can be assigned a different contracted edge toward a positive
root in the connected source.

Source: Baker–Norine, [§2.3, Theorem 2.14(3), p. 10](https://arxiv.org/pdf/0707.1309v2#page=10); the distinct-edge accounting is derived here. -/
public theorem total_ramification_nonneg (lg : Loopless G)
    (conn : (underlyingGraph G.end₁ G.end₂).Connected) (pos : 0 < mapDegree φ) :
    0 ≤ total G (ramification φ) := by
  classical
  have has : ∃ r, 0 < horizontal φ r := by
    by_contra! no
    have all (y) : overVertex φ y = 0 := by simp [overVertex, fun x => Nat.le_zero.mp (no x)]
    have : mapDegree φ = 0 := by simp [mapDegree, all]
    omega
  obtain ⟨r, hr⟩ := has; obtain ⟨p, m, inj⟩ := root_edges conn.preconnected r
  let Z := univ.filter fun x => horizontal φ x = 0
  let C := univ.filter fun e => φ.edge e = none
  have root_ne (x : Z) : x.val ≠ r := fun eq => hr.ne' (eq ▸ (mem_filter.mp x.prop).2)
  let chosen (x : Z) := (m x (root_ne x)).choose
  have bound : Z.card ≤ C.card := by
    let f (x : Z) : C := ⟨chosen x, mem_filter.mpr ⟨mem_univ _,
      zero_implies_vertical φ (mem_filter.mp x.prop).2 (m x (root_ne x)).choose_spec.1⟩⟩
    have hi : Function.Injective f := by
      intro x y eq; apply Subtype.ext; apply inj _ _ (root_ne x) (root_ne y)
      have same := congrArg some (congrArg Subtype.val eq)
      exact (m x (root_ne x)).choose_spec.2.trans (same.trans (m y (root_ne y)).choose_spec.2.symm)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi
  have nonzero : Zᶜ.card ≤ ∑ x, horizontal φ x := by
    rw [card_eq_sum_ones]
    refine (sum_le_sum (g := horizontal φ) ?_).trans
      (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    intro x hx; have := mem_compl.mp hx
    simp only [Z, mem_filter, mem_univ, true_and] at this; omega
  have twice : (∑ x, countAt φ x none) = 2 * C.card := by
    have part (x : G.Vertex) : countAt φ x none = ∑ e ∈ C, (if e ∈ star G x then 1 else 0) := by
      rw [countAt, card_filter, star, sum_filter]; dsimp [C]; rw [sum_filter]; apply sum_congr rfl
      intro e _; split_ifs <;> simp_all
    simp_rw [part]; rw [sum_comm]; simp_rw [ends_sum lg _ (fun _ => (1 : ℕ))]; simp [Nat.mul_comm]
  have whole := card_add_card_compl Z
  change 0 ≤ ∑ x, (2 * (horizontal φ x : ℤ) - 2 + (countAt φ x none : ℤ))
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, twice,
    Nat.cast_mul, Nat.cast_ofNat,
    sum_const, card_univ, nsmul_eq_mul]; omega

private lemma genus_nonneg (conn : (underlyingGraph G.end₁ G.end₂).Connected) : 0 ≤ genus G := by
  classical
  obtain ⟨r⟩ := conn.nonempty; obtain ⟨p, m, inj⟩ := root_edges conn.preconnected r
  let e (x : {v : G.Vertex // v ≠ r}) := (m x x.prop).choose
  have hi : Function.Injective e := by
    intro x y h; apply Subtype.ext; apply inj _ _ x.prop y.prop
    exact (m x x.prop).choose_spec.2.trans ((congrArg some h).trans (m y y.prop).choose_spec.2.symm)
  have le := Fintype.card_le_of_injective e hi
  rw [Fintype.card_subtype_compl (fun x => x = r)] at le; simp at le
  dsimp [genus]; omega

/-- **The genus cannot increase under the morphism.** For a positive-degree harmonic
map of connected loopless graphs the Euler-characteristic inequality and the genus
inequality both follow, even in the presence of vertical leaves.

Source: Baker–Norine, [§2.3, Theorem 2.14(3), p. 10](https://arxiv.org/pdf/0707.1309v2#page=10). -/
public theorem genus_bounds (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (src : (underlyingGraph G.end₁ G.end₂).Connected)
    (tgt : (underlyingGraph H.end₁ H.end₂).Connected)
    (pos : 0 < mapDegree φ) :
    (mapDegree φ : ℤ) * (2 * genus H - 2) ≤ 2 * genus G - 2 ∧ genus H ≤ genus G := by
  have eq := riemann_hurwitz_genus φ lg lh harm tgt.preconnected
  have non := total_ramification_nonneg φ lg src pos; change 0 ≤ ∑ x, ramification φ x at non
  have le : (mapDegree φ : ℤ) * (2 * genus H - 2) ≤ 2 * genus G - 2 := by omega
  refine ⟨le, ?_⟩; by_cases zero : genus H ≤ 0; · exact zero.trans (genus_nonneg src)
  have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ mapDegree φ by omega)
    (show 0 ≤ 2 * genus H - 2 by omega)
  rw [one_mul] at h; omega

private lemma null_constant (lg : Loopless G) (conn : (underlyingGraph G.end₁ G.end₂).Preconnected)
    {f : Divisor G} (zero : lap G f = 0) (u v : G.Vertex) : f u = f v := by
  have h := energy lg f f
  rw [zero] at h; simp [pair] at h
  have edge (e : G.Edge) : f (G.end₁ e) = f (G.end₂ e) := by
    have non (i : G.Edge) (_ : i ∈ univ) := mul_self_nonneg (f (G.end₁ i) - f (G.end₂ i))
    have t := (sum_eq_zero_iff_of_nonneg non).mp h.symm e (mem_univ _)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp t)
  obtain ⟨p⟩ := conn u v; induction p with
  | nil => rfl
  | cons adj _ ih =>
    obtain ⟨_, e, ends⟩ := (underlyingGraph_adj ..).mp adj; have := edge e; grind

-- After pulling a principal divisor back, trace its potential down and compose it
-- back up. Subtracting from degree times the original potential gives zero Laplacian.
-- Thus the original potential is constant along each fiber, *integrally*.
private lemma descend_principal (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (src : (underlyingGraph G.end₁ G.end₂).Preconnected)
    (tgt : (underlyingGraph H.end₁ H.end₂).Preconnected)
    (pos : 0 < mapDegree φ) {D : Divisor H} {f : Divisor G} (eq : lap G f = pull φ D) :
    ∃ g, lap H g = D := by
  classical
  let d : ℤ := mapDegree φ; let t := tracePotential φ f
  have traced : lap H t = d • D := (push_lap φ lg lh harm f).symm.trans
    ((congrArg (push φ) eq).trans (push_pull φ lg lh harm tgt D))
  have null : lap G (d • f - t ∘ φ.vertex) = 0 := by
    rw [map_sub, map_smul, lap_comp φ lh harm, traced, map_smul, eq, sub_self]
  have nz : d ≠ 0 := by dsimp [d]; omega
  have fibers {x z} (same : φ.vertex x = φ.vertex z) : f x = f z := by
    have h := null_constant lg src null x z
    change d * f x - t (φ.vertex x) = d * f z - t (φ.vertex z) at h
    rw [same, sub_left_inj] at h; exact mul_left_cancel₀ nz h
  choose s section_eq positive using positive_fiber φ lg lh harm tgt pos
  let g (y : H.Vertex) := f (s y)
  have fac : f = g ∘ φ.vertex := funext fun x => fibers (section_eq _).symm
  rw [fac, lap_comp φ lh harm] at eq; refine ⟨g, ?_⟩; funext y
  have h := congrFun eq (s y)
  change (horizontal φ (s y) : ℤ) * lap H g (φ.vertex (s y)) = _ * D (φ.vertex (s y)) at h
  rw [section_eq] at h; apply mul_left_cancel₀ _ h
  exact_mod_cast (positive y).ne'

/-- **Positive-degree pullback is injective on graph Jacobians.** Let the source and
target be connected loopless multigraphs and the morphism harmonic of positive degree.
On the source a potential with zero Laplacian is constant. Applying this to degree times a
potential minus its fiber trace composed with the vertex map shows that an integer
potential for a pulled-back divisor descends to an integer potential downstairs. This
is stronger than merely killing the kernel by the morphism degree.

Source: Baker–Norine, [§4.1, Theorem 4.13, p. 15](https://arxiv.org/pdf/0707.1309v2#page=15). The descent via the two Laplacian identities is proved here. -/
public theorem pullJac_injective (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (src : (underlyingGraph G.end₁ G.end₂).Preconnected)
    (tgt : (underlyingGraph H.end₁ H.end₂).Preconnected)
    (pos : 0 < mapDegree φ) : Function.Injective (pullJac φ lg lh harm tgt) := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro a ha
  induction a using Submodule.Quotient.induction_on with
  | _ D =>
    change (Submodule.Quotient.mk (p := principal G lg) (pullZero φ lg lh harm tgt D)) = 0 at ha
    obtain ⟨f, feq⟩ := (Submodule.Quotient.mk_eq_zero _).mp ha
    obtain ⟨g, eq⟩ := descend_principal φ lg lh harm src tgt pos (congrArg Subtype.val feq)
    apply (Submodule.Quotient.mk_eq_zero _).mpr; exact ⟨g, Subtype.ext eq⟩

/-- **Positive-degree push-forward is surjective on graph Jacobians.** For a harmonic
morphism of loopless multigraphs with connected target and positive degree, every target
vertex has a preimage of positive horizontal multiplicity. Lifting its coefficient to
one such vertex gives a representative of a preimage divisor class.

Source: Baker–Norine, [§4.1, Lemma 4.12, p. 14](https://arxiv.org/pdf/0707.1309v2#page=14). -/
public theorem pushJac_surjective (lg : Loopless G) (lh : Loopless H) (harm : IsHarmonic φ)
    (tgt : (underlyingGraph H.end₁ H.end₂).Preconnected) (pos : 0 < mapDegree φ) :
    Function.Surjective (pushJac φ lg lh harm) := by
  classical
  choose s section_eq _ using positive_fiber φ lg lh harm tgt pos
  intro a; induction a using Submodule.Quotient.induction_on with
  | _ D =>
    let E (x : G.Vertex) := if s (φ.vertex x) = x then D.val (φ.vertex x) else 0
    have eq : push φ E = D.val := by
      funext y; change ∑ x ∈ univ.filter (fun x => φ.vertex x = y), E x = D.val y
      rw [sum_eq_single (s y)]
      · simp [E, section_eq]
      · intro x xm ne; simp [E, (mem_filter.mp xm).2, Ne.symm ne]
      · simp [section_eq]
    have mem : E ∈ zeroDiv G := (total_push φ E).symm.trans ((congrArg (total H) eq).trans D.prop)
    exact ⟨(principal G lg).mkQ ⟨E, mem⟩, congrArg (principal H lh).mkQ (Subtype.ext eq)⟩

/-- **Degree equals zero only for wholly contracted maps.** A positive degree is
equivalent to the existence of a horizontal edge. This uses genuine target edge IDs;
no connectedness or non-degeneracy assumption is needed for the computed degree.

Source: Baker–Norine, [§2.1, Lemma 2.7, p. 8](https://arxiv.org/pdf/0707.1309v2#page=8), for harmonic morphisms. The maximum-fiber criterion for arbitrary endpoint morphisms is derived here. -/
public theorem degree_pos_iff : 0 < mapDegree φ ↔ ∃ e f, φ.edge e = some f := by
  constructor
  · intro pos; by_contra! no
    have counts (x : G.Vertex) (f : H.Edge) : countAt φ x (some f) = 0 := by
      rw [countAt, card_eq_zero, filter_eq_empty_iff]; exact fun e _ => no e f
    have hz (x) : horizontal φ x = 0 := by simp [horizontal, counts]
    have val (y) : overVertex φ y = 0 := by simp [overVertex, hz]
    simp [mapDegree, val] at pos
  · rintro ⟨e, f, eq⟩; let x := G.end₁ e; have inc : e ∈ star G x := at_star.mpr (Or.inl rfl)
    have c : 0 < countAt φ x (some f) := card_pos.mpr ⟨e, mem_filter.mpr ⟨inc, eq⟩⟩
    have h : 0 < horizontal φ x :=
      c.trans_le (Finset.le_sup (f := fun f => countAt φ x (some f)) (mapped φ inc eq))
    have le := single_le_sum (f := fun z => if φ.vertex z = φ.vertex x then horizontal φ z else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    have fiber : horizontal φ x ≤ overVertex φ (φ.vertex x) := by simpa [overVertex] using le
    exact (h.trans_le fiber).trans_le (Finset.le_sup (f := overVertex φ) (mem_univ _))

/-- **Positive degree is the nonconstant case.** On a connected source and loopless
target, a horizontal edge separates two vertex images; conversely a walk between unequal
images cannot consist entirely of contracted edges.

Source: Baker–Norine, [§2.1, Lemma 2.7, p. 8](https://arxiv.org/pdf/0707.1309v2#page=8). -/
public theorem nonconstant_iff (lh : Loopless H)
    (src : (underlyingGraph G.end₁ G.end₂).Preconnected) :
    (∃ x z, φ.vertex x ≠ φ.vertex z) ↔ 0 < mapDegree φ := by
  rw [degree_pos_iff]; constructor
  · rintro ⟨x, z, ne⟩; by_contra! no
    have edge (i) : φ.vertex (G.end₁ i) = φ.vertex (G.end₂ i) := by
      have h := φ.respects i; cases eq : φ.edge i with
      | none => simpa only [eq] using h
      | some f => exact (no i f eq).elim
    obtain ⟨p⟩ := src x z; apply ne; clear ne; induction p with
    | nil => rfl
    | cons adj _ ih => obtain ⟨_, i, h⟩ := (underlyingGraph_adj ..).mp adj; have := edge i; grind
  · rintro ⟨e, f, eq⟩; refine ⟨G.end₁ e, G.end₂ e, ?_⟩; have h := φ.respects e; rw [eq] at h
    have := lh f; grind

/-- **An independently executable harmonicity test.** It compares counts for each
target edge ID incident to each image vertex. Parallel target edges are separate tests.

Source: Baker–Norine, [§2.1, pp. 6–7](https://arxiv.org/pdf/0707.1309v2#page=7); this finite checker is derived here. -/
@[expose] public def check :=
  decide (∀ x, ∀ f ∈ star H (φ.vertex x), countAt φ x (some f) = horizontal φ x)

/-- **Correctness of the harmonicity test.** The checker returns true exactly when the
morphism is harmonic. It does not test connectedness, looplessness or positive degree.

Source: Baker–Norine, [§2.1, pp. 6–7](https://arxiv.org/pdf/0707.1309v2#page=7); verification is derived here. -/
public theorem check_spec : check φ = true ↔ IsHarmonic φ := decide_eq_true_iff

/-- **Evaluate the integral Laplacian at a vertex.** This formula exposes the endpoint
order convention for computing principal divisors from edge IDs.

Source: Baker–Norine, [§1.3, p. 4](https://arxiv.org/pdf/0707.1309v2#page=4), principal divisors. -/
public theorem lap_apply (f : Divisor G) (x : G.Vertex) : lap G f x =
    ∑ e ∈ star G x, (f x - f (if G.end₁ e = x then G.end₂ e else G.end₁ e)) := by unfold lap; rfl

/-- **Class represented by a degree-zero divisor.** Supply its total-zero proof and
pass to the quotient by integer firings.

Source: Baker–Norine, [§1.3, pp. 4–5](https://arxiv.org/pdf/0707.1309v2#page=5), the Jacobian quotient. -/
public def classOf (lg : Loopless G) (D : Divisor G) (h : ∑ x, D x = 0) : Jacobian G lg :=
  (principal G lg).mkQ ⟨D, h⟩

/-- **A class vanishes precisely for an integer principal divisor.** In particular
real-valued solvability of a Laplacian equation does not suffice.

Source: Baker–Norine, [§1.3, pp. 4–5](https://arxiv.org/pdf/0707.1309v2#page=5), divisor classes. -/
public theorem class_eq_zero_iff (lg : Loopless G) (D : Divisor G) (h : ∑ x, D x = 0) :
    classOf lg D h = 0 ↔ ∃ f, lap G f = D := by
  rw [classOf]; change Submodule.Quotient.mk (p := principal G lg) _ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨f, e⟩ => ⟨f, congrArg Subtype.val e⟩, fun ⟨f, e⟩ => ⟨f, Subtype.ext e⟩⟩

end EndpointMapMultigraph.FiniteMultigraph.Harmonic
