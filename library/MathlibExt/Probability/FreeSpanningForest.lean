/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the OpenAI math repository (`openai/math`):
`lean/ComparatorChallenges/FreeUniformSpanningForest.lean`,
revision `3344da59991ed94f9ba711217b29c1d760badfa6`, lines 12–139.
Project authors (formalization catalog preamble): OpenAI.
The source file has no separate copyright notice.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
meta import Mathlib.Init

/-!
# The graph-coded free spanning-forest cylinder law

A graph on `ℕ` is coded by a symmetric Boolean matrix with a false diagonal.
An unordered edge has a unique strictly increasing endpoint pair. For the free law,
finite exhaustions keep track of the edge sets as well as the vertex sets: their
members need not be induced subgraphs. The finite probabilities count unweighted
uniform spanning trees satisfying both the inclusion and exclusion constraints of a
cylinder. `HasCylinderLaw` requires a connected exhaustion and states the limiting
identities for a proposed law along every such exhaustion. It does not assert that
a factor rule or a law exists.

The model follows `FreeUniformSpanningForest.lean`, lines 12–139, from the OpenAI
math benchmark (commit `3344da59991ed94f9ba711217b29c1d760badfa6`). In contrast to
its `HasFUSFLaw` predicate, `HasCylinderLaw` explicitly requires an exhaustion
witness, so the limit condition cannot hold vacuously on a disconnected graph with
no connected exhaustion. For a connected graph on `ℕ`, an exhaustion can be formed
by adding each vertex and edge in turn, together with finite paths to a fixed
vertex. This observation is not a formal existence result in this module.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  [§10.1, pp. 339–342](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf#page=356),
  for the free limit along connected subgraphs, inclusion–exclusion cylinders, and
  independence of the exhaustion (Exercise 10.1).
* I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*,
  Annals of Probability 29 (2001), 1–65, <https://doi.org/10.1214/aop/1008956321>.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators ENNReal Topology

namespace MetaMathlibExt.FreeSpanningForest

/-- A symmetric Boolean adjacency matrix on `ℕ` with no diagonal edges. -/
abbrev GraphCode :=
  {g : ℕ → ℕ → Bool // (∀ u, g u u = false) ∧ (∀ u v, g u v = g v u)}

/-- A possible undirected edge, coded by a pair of vertices `u < v`. -/
abbrev EdgeCode := {e : ℕ × ℕ // e.1 < e.2}

/-- An assignment of inclusion bits to every possible edge. -/
abbrev Configuration := EdgeCode → Bool

/-- Interpret a graph code as a native `SimpleGraph`. -/
def GraphCode.toSimpleGraph (G : GraphCode) : SimpleGraph ℕ where
  Adj u v := G.1 u v = true
  symm := ⟨fun u v h => (G.2.2 v u).trans h⟩
  loopless := ⟨fun u h => Bool.false_ne_true ((G.2.1 u).symm.trans h)⟩

/-- Pull back both coordinates of the adjacency matrix along a permutation:
`(u, v)` is adjacent in the relabelled graph exactly when `(σ.symm u, σ.symm v)` is adjacent in `G`.
-/
def GraphCode.relabel (σ : Equiv.Perm ℕ) (G : GraphCode) : GraphCode :=
  ⟨fun u v => G.1 (σ.symm u) (σ.symm v),
    fun u => G.2.1 (σ.symm u), fun u v => G.2.2 (σ.symm u) (σ.symm v)⟩

/-- Sort two distinct vertices into the canonical edge code. -/
def EdgeCode.ofDistinct (u v : ℕ) (h : u ≠ v) : EdgeCode :=
  if huv : u < v then ⟨(u, v), huv⟩
  else ⟨(v, u), lt_of_le_of_ne (Nat.le_of_not_gt huv) h.symm⟩

/-- Relabel both endpoints and sort them again, since a permutation need not preserve order. -/
def EdgeCode.relabel (σ : Equiv.Perm ℕ) (e : EdgeCode) : EdgeCode :=
  EdgeCode.ofDistinct (σ e.1.1) (σ e.1.2) (fun h => e.2.ne (σ.injective h))

/-- Relabel the vertices carrying the random labels along the same permutation. -/
def relabelLabels (σ : Equiv.Perm ℕ) (U : ℕ → ℝ) : ℕ → ℝ :=
  U ∘ σ.symm

/-- A graph and label configuration determine an output bit at every possible edge. -/
abbrev FactorRule := GraphCode → (ℕ → ℝ) → Configuration

/-- The factor rule is jointly measurable in the graph code, labels and queried edge. -/
def RuleBorel (Φ : FactorRule) : Prop :=
  Measurable (fun q : GraphCode × ((ℕ → ℝ) × EdgeCode) => Φ q.1 q.2.1 q.2.2)

/-- Relabelling graphs, labels and queried edges simultaneously does not change the output bit. -/
def RuleEquivariant (Φ : FactorRule) : Prop :=
  ∀ (σ : Equiv.Perm ℕ) (G : GraphCode) (U : ℕ → ℝ) (e : EdgeCode),
    Φ (G.relabel σ) (relabelLabels σ U) (e.relabel σ) = Φ G U e

/-- A finite vertex set and a finite set of canonically coded edges. -/
structure FiniteSubgraph where
  vertices : Finset ℕ
  edges : Finset EdgeCode

/-- The native graph on a finite vertex set using exactly the indicated edges with both
endpoints in that set. -/
def graphOn (V : Finset ℕ) (E : Finset EdgeCode) : SimpleGraph ↥V where
  Adj u v := ∃ e ∈ E, e.1 = (min u.1 v.1, max u.1 v.1)
  symm := ⟨fun u v h => by simpa only [min_comm v.1 u.1, max_comm v.1 u.1] using h⟩
  loopless := ⟨by
    rintro v ⟨e, _, he⟩
    exact (lt_irrefl v.1) (by simpa only [he, min_self, max_self] using e.2)⟩

/-- For endpoints already in increasing order, adjacency is exactly membership of their code. -/
theorem graphOn_adj_iff {V : Finset ℕ} {E : Finset EdgeCode} {u v : ↥V}
    (h : u.1 < v.1) : (graphOn V E).Adj u v ↔ (⟨(u.1, v.1), h⟩ : EdgeCode) ∈ E := by
  change (∃ e ∈ E, e.1 = (min u.1 v.1, max u.1 v.1)) ↔ _
  rw [min_eq_left h.le, max_eq_right h.le]
  constructor
  · rintro ⟨e, he, hp⟩
    have heq : e = ⟨(u.1, v.1), h⟩ := Subtype.ext hp
    exact heq ▸ he
  · intro he
    exact ⟨⟨(u.1, v.1), h⟩, he, rfl⟩

/-- A finite connected subgraph has nonempty connected vertex set; all its listed edges
have endpoints there and belong to the ambient graph. -/
def FiniteSubgraph.ValidFor (K : FiniteSubgraph) (G : GraphCode) : Prop :=
  (∀ e ∈ K.edges, e.1.1 ∈ K.vertices ∧ e.1.2 ∈ K.vertices ∧
    G.toSimpleGraph.Adj e.1.1 e.1.2) ∧ (graphOn K.vertices K.edges).Connected

/-- A connected exhaustion is a sequence of valid finite nonempty connected subgraphs of `G`.
Their vertex and edge sets increase, and every edge of `G` appears in some stage. -/
def IsConnectedExhaustion (G : GraphCode) (H : ℕ → FiniteSubgraph) : Prop :=
  (∀ n, (H n).ValidFor G) ∧
    (∀ n, (H n).vertices ⊆ (H (n + 1)).vertices ∧ (H n).edges ⊆ (H (n + 1)).edges) ∧
    ∀ e : EdgeCode, G.toSimpleGraph.Adj e.1.1 e.1.2 → ∃ n, e ∈ (H n).edges

/-- In a valid finite connected subgraph, a spanning tree is a connected subset of its edges
with one fewer edge than there are vertices; connectivity is tested on the full vertex set. -/
def FiniteSubgraph.TreeOn (K : FiniteSubgraph) (T : Finset EdgeCode) : Prop :=
  T ⊆ K.edges ∧ T.card + 1 = K.vertices.card ∧ (graphOn K.vertices T).Preconnected

/-- Enumerate the spanning trees by filtering the finite powerset of the allowed edges. -/
noncomputable def FiniteSubgraph.spanningTrees (K : FiniteSubgraph) : Finset (Finset EdgeCode) := by
  classical
  exact K.edges.powerset.filter K.TreeOn

@[simp]
theorem FiniteSubgraph.mem_spanningTrees (K : FiniteSubgraph) (T : Finset EdgeCode) :
    T ∈ K.spanningTrees ↔ K.TreeOn T := by
  classical
  simp only [spanningTrees, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

/-- The proportion of spanning trees containing every required edge and no forbidden edge.
The ratio is zero when there are no spanning trees. -/
noncomputable def cylinderProbability (K : FiniteSubgraph) (required forbidden : Finset EdgeCode) :
    ℝ≥0∞ :=
  let good := K.spanningTrees.filter
    (fun T => (∀ e ∈ required, e ∈ T) ∧ ∀ e ∈ forbidden, e ∉ T)
  (good.card : ℝ≥0∞) / (K.spanningTrees.card : ℝ≥0∞)

/-- A cylinder that both requires and forbids an edge has probability zero. -/
theorem cylinderProbability_eq_zero_of_mem_both (K : FiniteSubgraph)
    (required forbidden : Finset EdgeCode) {e : EdgeCode}
    (hr : e ∈ required) (hf : e ∈ forbidden) :
    cylinderProbability K required forbidden = 0 := by
  have hgood : K.spanningTrees.filter
      (fun T => (∀ f ∈ required, f ∈ T) ∧ ∀ f ∈ forbidden, f ∉ T) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro T _ h
    exact h.2 e hf (h.1 e hr)
  unfold cylinderProbability
  rw [hgood]
  simp

/-- The event that an edge configuration contains the required edges and avoids the
forbidden ones. -/
def edgeCylinder (required forbidden : Finset EdgeCode) : Set Configuration :=
  {x | (∀ e ∈ required, x e = true) ∧ ∀ e ∈ forbidden, x e = false}

/-- Cylinder events pull back to measurable events when the individual edge bits are measurable. -/
theorem measurableSet_preimage_edgeCylinder {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Configuration) (hX : ∀ e, Measurable (fun ω => X ω e))
    (required forbidden : Finset EdgeCode) :
    MeasurableSet (X ⁻¹' edgeCylinder required forbidden) := by
  have h (A : Finset EdgeCode) (b : Bool) : MeasurableSet {ω | ∀ e ∈ A, X ω e = b} := by
    have hEq : {ω | ∀ e ∈ A, X ω e = b} = ⋂ e ∈ A, (fun ω => X ω e) ⁻¹' {b} := by
      ext ω
      simp
    rw [hEq]
    exact MeasurableSet.biInter A.finite_toSet.countable
      (fun e _ => (measurableSet_singleton b).preimage (hX e))
  exact (h required true).inter (h forbidden false)

/-- The uniform probability law on `[0,1]`, written as restricted Lebesgue measure. -/
noncomputable def unitIntervalLaw : Measure ℝ :=
  volume.restrict (Set.Icc 0 1)

/-- The label coordinates are measurable and their joint laws on every finite set of vertices
are products of the uniform law on `[0,1]`. -/
def IsVertexLabelIID {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : ℕ → Ω → ℝ) : Prop :=
  (∀ i, Measurable (U i)) ∧ ∀ (s : Finset ℕ) (A : ℕ → Set ℝ),
    (∀ i ∈ s, MeasurableSet (A i)) →
    μ {ω | ∀ i ∈ s, U i ω ∈ A i} = ∏ i ∈ s, unitIntervalLaw (A i)

/-- The empty joint law forces the sampling measure to have mass one. -/
theorem IsVertexLabelIID.measure_univ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : ℕ → Ω → ℝ} (h : IsVertexLabelIID μ U) : μ Set.univ = 1 := by
  simpa using h.2 ∅ (fun _ => Set.univ) (by simp)

/-- `X` has the free forest cylinder law if a connected exhaustion of `G` exists, each edge
coordinate of `X` is measurable, and along every connected exhaustion the finite
inclusion/exclusion probabilities converge to the corresponding cylinder masses under `μ`. -/
def HasCylinderLaw {Ω : Type*} [MeasurableSpace Ω] (G : GraphCode) (μ : Measure Ω)
    (X : Ω → Configuration) : Prop :=
  (∃ H : ℕ → FiniteSubgraph, IsConnectedExhaustion G H) ∧
    (∀ e, Measurable (fun ω => X ω e)) ∧
    ∀ H : ℕ → FiniteSubgraph, IsConnectedExhaustion G H → ∀ required forbidden : Finset EdgeCode,
      Filter.Tendsto (fun n => cylinderProbability (H n) required forbidden) Filter.atTop
        (𝓝 (μ (X ⁻¹' edgeCylinder required forbidden)))

/-- A rule works on `G` if, when the graph is connected and locally finite, applying it to
IID uniform vertex labels produces the free forest cylinder law. -/
def WorksOnGraph (Φ : FactorRule) (G : GraphCode) : Prop :=
  G.toSimpleGraph.Connected →
  (∀ u, Set.Finite {v | G.toSimpleGraph.Adj u v}) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (U : ℕ → Ω → ℝ),
    IsVertexLabelIID μ U → HasCylinderLaw G μ (fun ω => Φ G (fun v => U v ω))

/-- A free spanning-forest factor rule is jointly Borel, permutation-equivariant, and
has the required cylinder law on every connected locally finite graph on `ℕ`. -/
def IsFreeSpanningForestFactor (Φ : FactorRule) : Prop :=
  RuleBorel Φ ∧ RuleEquivariant Φ ∧ ∀ G, WorksOnGraph Φ G

end MetaMathlibExt.FreeSpanningForest
