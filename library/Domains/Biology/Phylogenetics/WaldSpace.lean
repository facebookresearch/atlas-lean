/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Relation

/-!
# Wald space

The wald space `𝒲_N` of Garba, Nye, Lueg and Huckemann is a space of phylogenetic forests on the
leaves `1, …, N`. A forest of `𝒲̃_N` (`IsWaldForest`) is a finite forest whose labelled vertices
are exactly its leaves and whose other vertices have degree at least `3`, with edge lengths
`ℓ ∈ [0, ∞]` and weights `λ = 1 - e^{-ℓ}` (`weight`, with `λ = 1` at `ℓ = ∞`), in which the path
between two distinct leaves of one tree has an edge of positive weight. Forests are taken up to
isomorphism preserving labels and weights (`Iso`, `WaldForestClass`), and then identified with the
results of two boundary operations: contracting the internal edges of weight `0`
(`IsBHVBoundary`) and cutting an edge of weight `1`, with the unlabelled vertices of degree `2`
that this creates suppressed (`IsBoundaryAtInfinity`). The equivalence they generate is
`WaldEquiv`, and `WaldSpace N = 𝒲̃_N / ∼`. The page's bound `N ≥ 2` is a field of
`LabelledForest`.

## Main definitions

* `LabelledForest`: a finite forest with `N` labelled vertices and edge lengths in `[0, ∞]`.
* `weight`: the weight `1 - e^{-ℓ}` of an edge of length `ℓ`.
* `IsLeaf`, `LabelledIffLeaf`, `UnlabelledDegreeGeThree`, `PositiveEdgeBetweenLeaves`,
  `IsWaldForest`: leaves and the three conditions on the forests of `𝒲̃_N`.
* `Iso`, `isoSetoid`, `WaldForestClass`: isomorphism preserving labels and weights, and `𝒲̃_N`.
* `IsInternalEdge`, `ZeroWeightInternal`, `IsBHVBoundary`: the BHV boundary.
* `cutGraph`, `IsKeptAfterCut`, `IsSuppressedAfterCut`, `IsBoundaryAtInfinity`: the boundary at
  infinity.
* `WaldStep`, `WaldEquiv`, `WaldSpace`: the identifications, the equivalence `∼` they generate,
  and the wald space.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.Wald

open scoped ENNReal

/-- **Weight of an edge**: an edge of length $\ell \in [0, \infty]$ has weight
$\lambda = 1 - e^{-\ell} \in [0, 1]$, and an edge of infinite length has weight $1$.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
noncomputable def weight (ℓ : ℝ≥0∞) : ℝ :=
  if ℓ = ⊤ then 1 else 1 - Real.exp (-ℓ.toReal)

/-- **A finite forest with $N$ labelled vertices and edge lengths in $[0, \infty]$**, for
$N \ge 2$: a finite graph without cycles on a vertex type, a length in $[0, \infty]$ for each
edge, and an injective labelling of $N$ vertices; the label $i \in \{0, \dots, N - 1\}$ stands
for the leaf label $i + 1 \in \{1, \dots, N\}$. Only the lengths of the edges of the graph are
used. The bound $N \ge 2$ is the page's; the definitions do not use it.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
structure LabelledForest (N : ℕ) : Type 1 where
  /-- The vertex type. -/
  V : Type
  /-- The vertex type is finite. -/
  [fintype : Fintype V]
  /-- Vertices have decidable equality. -/
  [decEq : DecidableEq V]
  /-- The forest. -/
  G : SimpleGraph V
  /-- Adjacency is decidable, so that degrees are defined. -/
  [decRel : DecidableRel G.Adj]
  /-- The graph has no cycle. -/
  isAcyclic : G.IsAcyclic
  /-- The length of each edge. -/
  len : Sym2 V → ℝ≥0∞
  /-- The labelling of $N$ vertices. -/
  label : Fin N → V
  /-- Distinct labels mark distinct vertices. -/
  label_injective : Function.Injective label
  /-- The page's bound on the number of labels. -/
  two_le : 2 ≤ N

attribute [instance] LabelledForest.fintype LabelledForest.decEq LabelledForest.decRel

variable {N : ℕ}

/-- A **leaf** of a forest: a vertex of degree one or an isolated vertex.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def IsLeaf (F : LabelledForest N) (v : F.V) : Prop :=
  F.G.degree v ≤ 1

/-- **Condition 1 on the forests of wald space**: the labelled vertices are exactly the leaves,
so that the labelling is a bijection from the labels onto the leaves.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def LabelledIffLeaf (F : LabelledForest N) : Prop :=
  ∀ v, v ∈ Set.range F.label ↔ IsLeaf F v

/-- **Condition 2 on the forests of wald space**: every unlabelled vertex has degree at least
$3$.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def UnlabelledDegreeGeThree (F : LabelledForest N) : Prop :=
  ∀ v, v ∉ Set.range F.label → 3 ≤ F.G.degree v

/-- **Condition 3 on the forests of wald space**: the path between any two distinct leaves of
the same tree contains an edge of positive weight. Leaves in different trees are joined by no
path, and a single pendant edge may have weight $0$.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def PositiveEdgeBetweenLeaves (F : LabelledForest N) : Prop :=
  ∀ u v, IsLeaf F u → IsLeaf F v → u ≠ v → ∀ p : F.G.Walk u v, p.IsPath →
    ∃ e ∈ p.edges, 0 < weight (F.len e)

/-- **The forests of $\widetilde{\mathcal W}_N$**: the finite forests with $N$ labelled vertices
and edge lengths in $[0, \infty]$ that satisfy the three conditions: the labelled vertices are
exactly the leaves, every unlabelled vertex has degree at least $3$, and the path between any two
distinct leaves of one tree has an edge of positive weight.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def IsWaldForest (F : LabelledForest N) : Prop :=
  LabelledIffLeaf F ∧ UnlabelledDegreeGeThree F ∧ PositiveEdgeBetweenLeaves F

/-- **Isomorphism of forests preserving labels and weights**: a graph isomorphism that sends each
labelled vertex to the vertex with the same label and gives each edge the weight of its preimage.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def Iso (F F' : LabelledForest N) : Prop :=
  ∃ e : F.G ≃g F'.G, (∀ i, e (F.label i) = F'.label i) ∧
    ∀ a b, F.G.Adj a b → weight (F'.len s(e a, e b)) = weight (F.len s(a, b))

/-- **Isomorphism preserving labels and weights, as a setoid** on the forests of
$\widetilde{\mathcal W}_N$.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def isoSetoid : Setoid {F : LabelledForest N // IsWaldForest F} where
  r F F' := Iso F.1 F'.1
  iseqv := by
    refine ⟨fun F => ⟨RelIso.refl _, fun _ => rfl, fun _ _ _ => rfl⟩,
      fun {F F'} h => ?_, fun {F F' F''} h h' => ?_⟩
    · obtain ⟨e, hlab, hw⟩ := h
      refine ⟨e.symm, fun i => ?_, fun a b hab => ?_⟩
      · rw [← hlab, RelIso.symm_apply_apply]
      · have hab' : F.1.G.Adj (e.symm a) (e.symm b) := by
          rw [← e.map_rel_iff, RelIso.apply_symm_apply, RelIso.apply_symm_apply]
          exact hab
        have := hw (e.symm a) (e.symm b) hab'
        rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at this
        exact this.symm
    · obtain ⟨e, hlab, hw⟩ := h
      obtain ⟨e', hlab', hw'⟩ := h'
      refine ⟨e.trans e', fun i => ?_, fun a b hab => ?_⟩
      · simp only [RelIso.trans_apply, hlab, hlab']
      · simp only [RelIso.trans_apply]
        rw [hw' (e a) (e b) (e.map_rel_iff.mpr hab), hw a b hab]

/-- **The space $\widetilde{\mathcal W}_N$**: the forests satisfying the three conditions, up to
isomorphism preserving labels and weights.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def WaldForestClass (N : ℕ) : Type 1 :=
  Quotient (isoSetoid (N := N))

/-- An **internal edge** of a forest: an edge neither of whose endpoints is a leaf. The other
edges, which have a leaf as an endpoint, are pendant.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def IsInternalEdge (F : LabelledForest N) (a b : F.V) : Prop :=
  F.G.Adj a b ∧ ¬IsLeaf F a ∧ ¬IsLeaf F b

/-- Two vertices are joined by an **internal edge of weight zero**.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def ZeroWeightInternal (F : LabelledForest N) (a b : F.V) : Prop :=
  IsInternalEdge F a b ∧ weight (F.len s(a, b)) = 0

/-- **BHV boundary**: the second forest is the result of contracting every internal edge of
weight zero of the first, merging its endpoints, with the pendant edges of weight zero left in
place. A map sends each vertex of the first forest to the vertex of the second it is merged into:
two vertices are merged exactly when a chain of internal edges of weight zero joins them, the
other edges of the first forest are the edges of the second with their weights, and labels are
kept. Taking for the result any forest with
such a map, so the result up to isomorphism preserving labels and weights, is introduced here;
the page's contraction is the intended one.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def IsBHVBoundary (F F' : LabelledForest N) : Prop :=
  ∃ φ : F.V → F'.V, Function.Surjective φ ∧
    (∀ a b, φ a = φ b ↔ Relation.ReflTransGen (ZeroWeightInternal F) a b) ∧
    (∀ x y, F'.G.Adj x y ↔
      ∃ a b, φ a = x ∧ φ b = y ∧ F.G.Adj a b ∧ ¬ZeroWeightInternal F a b) ∧
    (∀ a b, F.G.Adj a b → ¬ZeroWeightInternal F a b →
      weight (F'.len s(φ a, φ b)) = weight (F.len s(a, b))) ∧
    ∀ i, φ (F.label i) = F'.label i

/-- The graph after **cutting an edge** of a forest: the graph of the forest with that edge
deleted.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
abbrev cutGraph (F : LabelledForest N) (u v : F.V) : SimpleGraph F.V :=
  F.G.deleteEdges {s(u, v)}

/-- After cutting an edge, a vertex **lies in a component containing a label**; the components
containing no label are discarded.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def IsKeptAfterCut (F : LabelledForest N) (u v w : F.V) : Prop :=
  ∃ i, (cutGraph F u v).Reachable w (F.label i)

/-- After cutting an edge, a vertex is **an unlabelled vertex of degree $2$ created by the cut**,
to be suppressed: an unlabelled endpoint of the cut edge whose degree drops to $2$.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def IsSuppressedAfterCut (F : LabelledForest N) (u v w : F.V) : Prop :=
  (w = u ∨ w = v) ∧ w ∉ Set.range F.label ∧ (cutGraph F u v).degree w = 2

/-- **Boundary at infinity**: the second forest is the result of cutting one edge of weight $1$
of the first, internal or pendant, keeping isolated labelled vertices, discarding the components
that contain no label, and suppressing each unlabelled vertex of degree $2$ created by the cut:
its two edges, of weights $a$ and $b$, are replaced by one edge of weight $a + b - ab$ joining
its neighbours. An injective map identifies the vertices of the second forest with the vertices
of the first that are kept and not suppressed; the edges of the second forest are the remaining
edges of the first with their weights and the merged edges. One application cuts one edge; a new
edge of weight $1$ is cut by a later application. Taking for the result any forest with such a
map, so the result up to isomorphism preserving labels and weights, is introduced here; the
page's operation is the intended one.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def IsBoundaryAtInfinity (F F' : LabelledForest N) : Prop :=
  ∃ u v : F.V, F.G.Adj u v ∧ weight (F.len s(u, v)) = 1 ∧
    ∃ ι : F'.V → F.V, Function.Injective ι ∧
      (∀ w, w ∈ Set.range ι ↔ IsKeptAfterCut F u v w ∧ ¬IsSuppressedAfterCut F u v w) ∧
      (∀ i, ι (F'.label i) = F.label i) ∧
      (∀ x y, F'.G.Adj x y ↔ (cutGraph F u v).Adj (ι x) (ι y) ∨
        (x ≠ y ∧ ∃ w, IsSuppressedAfterCut F u v w ∧ (cutGraph F u v).Adj (ι x) w ∧
          (cutGraph F u v).Adj w (ι y))) ∧
      (∀ x y, (cutGraph F u v).Adj (ι x) (ι y) →
        weight (F'.len s(x, y)) = weight (F.len s(ι x, ι y))) ∧
      ∀ x y w, x ≠ y → IsSuppressedAfterCut F u v w → (cutGraph F u v).Adj (ι x) w →
        (cutGraph F u v).Adj w (ι y) →
        weight (F'.len s(x, y)) = weight (F.len s(ι x, w)) + weight (F.len s(w, ι y)) -
          weight (F.len s(ι x, w)) * weight (F.len s(w, ι y))

/-- **Identification by a boundary operation** on $\widetilde{\mathcal W}_N$: the second class
holds the result of a boundary operation, the BHV boundary or the boundary at infinity, on a
forest of the first class.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def WaldStep (x y : WaldForestClass N) : Prop :=
  ∃ F F' : {F : LabelledForest N // IsWaldForest F},
    (Quotient.mk isoSetoid F : WaldForestClass N) = x ∧
      (Quotient.mk isoSetoid F' : WaldForestClass N) = y ∧
      (IsBHVBoundary F.1 F'.1 ∨ IsBoundaryAtInfinity F.1 F'.1)

/-- **The equivalence $\sim$ on $\widetilde{\mathcal W}_N$**: the equivalence relation generated by
the identifications of a forest with the result of a boundary operation.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def WaldEquiv : WaldForestClass N → WaldForestClass N → Prop :=
  Relation.EqvGen (WaldStep (N := N))

/-- **Wald space** $\mathcal W_N = \widetilde{\mathcal W}_N / \sim$.

Source: as defined on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/wald-space.md`,
which credits [M. K. Garba et al., *Information geometry for phylogenetic trees* (Sections 2.1,
2.2 and 2.4, especially the boundary at infinity rule and the caption to Figure
3)][garba2021information] (not read; unverified). -/
def WaldSpace (N : ℕ) : Type 1 :=
  Quot (WaldEquiv (N := N))

end Domains.Biology.Phylogenetics.Wald
