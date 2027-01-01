/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.SimpleGraph.Planarity

/-!
# Holant problems and planar matchgate signatures

For the Holant sum we use a signature grid on a finite graph; `SignatureGrid` itself allows
arbitrary carriers. Vertices carry complex-valued functions of the Boolean values on their
incident edges, taken in a fixed order. The Holant value sums the product of these functions
over all Boolean edge assignments. This module gives signatures,
signature grids over a set of signatures, the Holant value, bipartite signature grids,
the `ExactOne` signatures, the perfect matchings of a signature grid, and planar matchgates
with their standard signatures. That bipartite grids with `ExactOne` signatures on both sides
count perfect matchings is the target statement
`holant_exactOne_bipartite_eq_card_perfectMatchings`.

## Implementation notes

* A signature grid allows several edges between two vertices and edges with both ends at one
  vertex, as in the multigraphs of Young's §2; every edge has exactly two ends.
* A planar matchgate is an edge-weighted simple graph with a crossing-free straight-line drawing,
  in the sense of `SimpleGraph.IsPlanar`, of the graph with one new vertex adjacent exactly to the
  external nodes (`withApex`), in which the external nodes lie in counterclockwise order around
  the new vertex (`IsOrderedApexDrawing`).

Source: B. Young, “The Converse of the Real Orthogonal Holant Theorem”, TheoretiCS 5 (2026),
Article 15, https://doi.org/10.46298/theoretics.26.15, §2.1, pp. 5–6; H. Guo and P. Lu, “On the
Complexity of Holant Problems”, in *The Constraint Satisfaction Problem: Complexity and
Approximability*, Dagstuhl Follow-Ups 7 (2017), pp. 159–177, §2, pp. 161–162; J.-Y. Cai and
P. Lu, “Holographic algorithms: from art to science”, Journal of Computer and System Sciences
77(1):41–61 (2011), https://doi.org/10.1016/j.jcss.2010.06.005, §2, p. 43.
-/

@[expose] public section

namespace Cslib.Complexity.Holant

/-- **Signature.**
A signature of arity `n` is a function `(Fin n → Bool) → ℂ`, a complex-valued function of `n`
Boolean variables; a `Signature` packs the arity with the function.

Source: H. Guo and P. Lu, “On the Complexity of Holant Problems”, in *The Constraint
Satisfaction Problem: Complexity and Approximability*, Dagstuhl Follow-Ups 7 (2017),
pp. 159–177, §2, p. 161 (functions on the Boolean domain with values in `ℂ`). -/
abbrev Signature : Type :=
  Σ n : ℕ, (Fin n → Bool) → ℂ

/-- **Signature grid.**
A signature grid with vertex set `V` and edge set `E` gives each vertex `v` a degree `deg v`, an
ordering `incident v` of its incident edges, and a signature `signature v` of arity `deg v`, whose
`i`-th variable is the value on the edge `incident v i`. Every edge has exactly two ends, that
is, it occurs exactly twice among the incidences of all vertices.

Source: B. Young, “The Converse of the Real Orthogonal Holant Theorem”, TheoretiCS 5 (2026),
Article 15, https://doi.org/10.46298/theoretics.26.15, §2.1, pp. 5–6 (a signature grid over a
multigraph, with an ordering of the edges incident to each vertex). -/
structure SignatureGrid (V E : Type*) where
  /-- The degree of each vertex. -/
  deg : V → ℕ
  /-- The edges incident to each vertex, in order. -/
  incident : (v : V) → Fin (deg v) → E
  /-- Every edge has exactly two ends. -/
  two_ends : ∀ e : E, Nat.card {p : (v : V) × Fin (deg v) // incident p.1 p.2 = e} = 2
  /-- The signature at each vertex, of arity its degree. -/
  signature : (v : V) → (Fin (deg v) → Bool) → ℂ

namespace SignatureGrid

variable {V E : Type*}

/-- **Signature grid over a set of signatures.**
The signature at every vertex belongs to `𝓕`.

Source: B. Young, “The Converse of the Real Orthogonal Holant Theorem”, TheoretiCS 5 (2026),
Article 15, https://doi.org/10.46298/theoretics.26.15, §2.1, pp. 5–6 (an `F`-grid). -/
def IsOver (Ω : SignatureGrid V E) (𝓕 : Set Signature) : Prop :=
  ∀ v, (⟨Ω.deg v, Ω.signature v⟩ : Signature) ∈ 𝓕

/-- **Holant value.**
`Holant_Ω = ∑ σ : E → Bool, ∏ v, f_v (σ|E(v))`, where `σ|E(v)` lists the values of `σ` on the
edges incident to `v` in their order.

Source: B. Young, “The Converse of the Real Orthogonal Holant Theorem”, TheoretiCS 5 (2026),
Article 15, https://doi.org/10.46298/theoretics.26.15, §2.1, pp. 5–6, (1); H. Guo and P. Lu, “On the
Complexity of Holant Problems”, Dagstuhl Follow-Ups 7 (2017), pp. 159–177, §2, (1), p. 161. -/
noncomputable def holant [Fintype V] [Fintype E] [DecidableEq E] (Ω : SignatureGrid V E) : ℂ :=
  ∑ σ : E → Bool, ∏ v, Ω.signature v fun i => σ (Ω.incident v i)

/-- **Bipartite signature grid.**
A signature grid on the vertices `U ⊕ W` is a bipartite grid for `𝓕 | 𝓖` when the vertices of
`U` carry signatures in `𝓕`, those of `W` carry signatures in `𝓖`, and every edge has one end in
`U` and one in `W`.

Source: B. Young, “The Converse of the Real Orthogonal Holant Theorem”, TheoretiCS 5 (2026),
Article 15, https://doi.org/10.46298/theoretics.26.15, §2.1, pp. 5–6 (the problem `Holant(F | F′)`);
H. Guo and P. Lu, “On the Complexity of Holant Problems”, Dagstuhl Follow-Ups 7 (2017),
pp. 159–177, §2, p. 162. -/
def IsBipartiteOver {U W : Type*} (Ω : SignatureGrid (U ⊕ W) E) (𝓕 𝓖 : Set Signature) :
    Prop :=
  (∀ u, (⟨Ω.deg (.inl u), Ω.signature (.inl u)⟩ : Signature) ∈ 𝓕) ∧
    (∀ w, (⟨Ω.deg (.inr w), Ω.signature (.inr w)⟩ : Signature) ∈ 𝓖) ∧
    ∀ e, (∃ u i, Ω.incident (.inl u) i = e) ∧ ∃ w j, Ω.incident (.inr w) j = e

/-- **Perfect matching of a signature grid.**
A set `M` of edges such that every vertex has exactly one incidence on an edge of `M`.

Source: B. Young, “The Converse of the Real Orthogonal Holant Theorem”, TheoretiCS 5 (2026),
Article 15, https://doi.org/10.46298/theoretics.26.15, §2.1, pp. 5–6 (the perfect matchings in the
multigraph underlying a signature grid). -/
def IsPerfectMatching (Ω : SignatureGrid V E) (M : Set E) : Prop :=
  ∀ v, ∃! i : Fin (Ω.deg v), Ω.incident v i ∈ M

end SignatureGrid

/-- **The `ExactOne` signature.**
The signature of arity `n` that is `1` on inputs of Hamming weight `1` and `0` otherwise.

Source: B. Young, “The Converse of the Real Orthogonal Holant Theorem”, TheoretiCS 5 (2026),
Article 15, https://doi.org/10.46298/theoretics.26.15, §2.1, pp. 5–6; H. Guo and P. Lu, “On the
Complexity of Holant Problems”, Dagstuhl Follow-Ups 7 (2017), pp. 159–177, §2, p. 161
(`ExactOne_k`). -/
def exactOne (n : ℕ) : (Fin n → Bool) → ℂ :=
  fun x => if (Finset.univ.filter fun i => x i = true).card = 1 then 1 else 0

/-- **The `ExactOne` signatures.**
The set of the signatures `exactOne n`, one of each arity `n`.

Source: H. Guo and P. Lu, “On the Complexity of Holant Problems”, Dagstuhl Follow-Ups 7 (2017),
pp. 159–177, §2, p. 161 (the set `EO` of `ExactOne_k` functions for all `k`). -/
def exactOneSignatures : Set Signature :=
  Set.range fun n => ⟨n, exactOne n⟩

/-- **Apex extension.**
The simple graph on `Option V` that adds to `G` one new vertex `none`, adjacent exactly to the
vertices of `X`.

Source: J.-Y. Cai and P. Lu, “Holographic algorithms: from art to science”, Journal of Computer
and System Sciences 77(1):41–61 (2011), https://doi.org/10.1016/j.jcss.2010.06.005, §2, p. 43
(external nodes on the external face of a planar graph); expressing that condition by this
construction is this module's. -/
def withApex {V : Type*} (G : SimpleGraph V) (X : Set V) : SimpleGraph (Option V) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | some v, some w => G.Adj v w
    | none, some w => w ∈ X
    | _, _ => False

/-- **Counterclockwise order around a point.**
The points `p 0, …, p (k - 1)` of the plane lie in counterclockwise order around the point `c`
when, for some angle `θ`, the arguments of the vectors `p i - c` (taking the zero vector's
argument to be 0), taken in `[θ, θ + 2π)`, strictly increase with `i`.

Source: J.-Y. Cai and P. Lu, “Holographic algorithms: from art to science”, Journal of Computer
and System Sciences 77(1):41–61 (2011), https://doi.org/10.1016/j.jcss.2010.06.005, §2, p. 43
(external nodes ordered counterclockwise); expressing the order through arguments around a point
is this module's. -/
def IsCCWAround (c : ℝ × ℝ) {k : ℕ} (p : Fin k → ℝ × ℝ) : Prop :=
  ∃ θ : ℝ, StrictMono fun i =>
    toIcoMod Real.two_pi_pos θ (Complex.arg ⟨(p i).1 - c.1, (p i).2 - c.2⟩)

/-- **Ordered apex drawing.**
A map `f` from the vertices of `withApex G (Set.range e)` to the plane is an ordered apex drawing
when it is injective, any two different edges of the apex extension, drawn as closed segments,
meet only in common ends, and the nodes `e 0, …, e (k - 1)` lie in counterclockwise order around
the new vertex.

Source: J.-Y. Cai and P. Lu, “Holographic algorithms: from art to science”, Journal of Computer
and System Sciences 77(1):41–61 (2011), https://doi.org/10.1016/j.jcss.2010.06.005, §2, p. 43
(a planar matchgate whose external nodes lie on the external face, ordered counterclockwise);
expressing that condition by this drawing is this module's. -/
def IsOrderedApexDrawing {V : Type*} (G : SimpleGraph V) {k : ℕ} (e : Fin k → V)
    (f : Option V → ℝ × ℝ) : Prop :=
  Function.Injective f ∧
    (∀ ⦃v w x y⦄, (withApex G (Set.range e)).Adj v w → (withApex G (Set.range e)).Adj x y →
      ({v, w} : Set (Option V)) ≠ {x, y} →
      SimpleGraph.Segment (f v) (f w) ∩ SimpleGraph.Segment (f x) (f y) ⊆
        ({f v, f w} : Set (ℝ × ℝ)) ∩ {f x, f y}) ∧
    IsCCWAround (f none) fun i => f (some (e i))

/-- **Planar matchgate.**
A planar matchgate with `k` external nodes is a simple graph `graph` on `V` with complex edge
weights `weight` and an injective list `external` of `k` external nodes, such that the apex
extension `withApex graph (Set.range external)` has an ordered apex drawing: a crossing-free
straight-line drawing in which `external 0, …, external (k - 1)` lie in counterclockwise order
around the new vertex.

Source: J.-Y. Cai and P. Lu, “Holographic algorithms: from art to science”, Journal of Computer
and System Sciences 77(1):41–61 (2011), https://doi.org/10.1016/j.jcss.2010.06.005, §2, p. 43
(a matchgate `(G, X)` on a weighted planar graph, with the external nodes on the external face,
ordered counterclockwise); expressing the external face and the order through the apex extension
is this module's. -/
structure PlanarMatchgate (V : Type*) [Finite V] (k : ℕ) where
  /-- The underlying graph. -/
  graph : SimpleGraph V
  /-- The edge weights. -/
  weight : Sym2 V → ℂ
  /-- The external nodes, in order. -/
  external : Fin k → V
  /-- The external nodes are distinct. -/
  external_injective : Function.Injective external
  /-- The apex extension has a crossing-free straight-line drawing with the external nodes in
  counterclockwise order around the new vertex. -/
  planar : ∃ f : Option V → ℝ × ℝ, IsOrderedApexDrawing graph external f

namespace PlanarMatchgate

variable {V : Type*} [Finite V] {k : ℕ}

/-- **Weighted sum of perfect matchings.**
`PerfMatch(G − Z)`: the sum, over the perfect matchings `M` of the graph with the vertices of
`Z` removed, of the product of the weights of the edges of `M`.

Source: J.-Y. Cai and P. Lu, “Holographic algorithms: from art to science”, Journal of Computer
and System Sciences 77(1):41–61 (2011), https://doi.org/10.1016/j.jcss.2010.06.005, §2, p. 43
(`PerfMatch(G − Z)`). -/
noncomputable def perfMatch (Γ : PlanarMatchgate V k) (Z : Set V) : ℂ :=
  ∑ᶠ (M : Γ.graph.Subgraph) (_ : M.IsMatching ∧ M.verts = Zᶜ), ∏ᶠ e ∈ M.edgeSet, Γ.weight e

/-- **Standard signature.**
The standard signature of `Γ` assigns to each `z : Fin k → Bool` the weighted sum of the perfect
matchings of the graph with the external nodes `external i` with `z i = true` removed.

Source: J.-Y. Cai and P. Lu, “Holographic algorithms: from art to science”, Journal of Computer
and System Sciences 77(1):41–61 (2011), https://doi.org/10.1016/j.jcss.2010.06.005, §2, p. 43
(`G^{i₁…iₘ} = PerfMatch(G − Z)`, where `Z` has the characteristic sequence `i₁…iₘ`). -/
noncomputable def standardSignature (Γ : PlanarMatchgate V k) : (Fin k → Bool) → ℂ :=
  fun z => Γ.perfMatch {v | ∃ i, z i = true ∧ Γ.external i = v}

end PlanarMatchgate

end Cslib.Complexity.Holant
