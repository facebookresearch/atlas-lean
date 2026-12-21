/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import MathlibExt.Combinatorics.SimpleGraph.LapMatrixCompleteOn
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Phylosymmetric algebras

A rooted tree whose leaves are the states `X` (for example the amino acids) is recorded by its
hierarchy `H`, the set of its clusters (`Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy`).
Its non-leaf vertices are the clusters with at least two states
(`MultifurcatingHistories.internalNodes`), and the children of a vertex are the maximal clusters
strictly inside it (`MultifurcatingHistories.children`). Each vertex `u` carries a rate `ω(u)`, and
the rate of change between states `x ≠ y` is the rate at their most recent common ancestor
(`mrca`, `modelRateMatrix`). For a rate `α`, the α-mrca graph `G_α` (`rateGraph`) joins the pairs
of states at rate `α`, and `Q_α = -L(G_α)` (`rateMatrix`) is minus its Laplacian. The
phylosymmetric algebra is `𝒬_𝒯 = span_ℝ {Q_α}` (`phylosymmetricAlgebra`).

Following Hendriksen and Shore (2020):

* `rateGraph_adj_iff_mem_children`: with a different rate at each non-leaf vertex, the α-mrca
  graph of the rate of a vertex `u` is the complete multipartite graph on the leaves below `u`,
  with one part per child of `u`, plus isolated vertices;
* `modelRateMatrix_eq_sum`: the rate matrix of the model is `Q = ∑_α α Q_α`;
* `treeInducedGraphSet_bijOn`: a hierarchy is determined by its tree-induced graph set, the set of
  the mrca graphs of its non-leaf vertices;
* `rateMatrix_mul_of_subset_child`, `rateMatrix_mul_of_incomparable` and
  `rateMatrix_mul_self_apply`: the products of the rate matrices, for distinct rates;
* `mul_mem_phylosymmetricAlgebra`: for distinct rates, `𝒬_𝒯` is a commutative matrix algebra;
* `exp_smul_modelRateMatrix_sub_one_mem`: for distinct rates, the transition matrices `e^{tQ}`
  lie in `I + 𝒬_𝒯`;
* `mul_mem_phylosymmetricAlgebra_update_iff`: giving two non-leaf vertices one rate keeps the
  algebra closed under products exactly when one of them is the parent of the other or they are
  siblings with the same number of leaves.

## Implementation notes

The source defines tree-induced graph sets by properties of their graphs (its Definition 4) and
matches them with the sets of mrca graphs of trees (its Theorem 1 and the remark after its
Definition 5). Here `treeInducedGraphSet` defines the tree-induced graph set of a hierarchy
directly, as the set of the mrca graphs of its non-leaf vertices, and `treeInducedGraphSet_bijOn`
is a bijection onto these sets.

The proofs write minus the Laplacian of the mrca graph of the vertex with cluster `C` as
`-L(K_C) + ∑_E L(K_E)`, over the children `E` of `C`, where `K_S` is the complete graph on `S`
(`SimpleGraph.completeOn`), and multiply such matrices with
`SimpleGraph.lapMatrix_completeOn_mul_of_subset` and
`SimpleGraph.lapMatrix_completeOn_mul_of_disjoint`. Matrices whose rows sum to zero are compared
through their off-diagonal entries (`Matrix.eq_of_offDiag_of_mulVec_one`).

## References

* M. Hendriksen and J. A. Shore, *Phylosymmetric algebras: mathematical properties of a new tool
  in phylogenetics*, Bulletin of Mathematical Biology 82 (2020), 151,
  https://doi.org/10.1007/s11538-020-00832-w (not read).
* M. Hendriksen and J. A. Shore, *Phylosymmetric algebras: mathematical properties of a new tool
  in phylogenetics*, arXiv:2009.11599v1 (2020), Sections 2–5: the version read, whose numbering
  the locators of this module follow.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.PhylosymmetricAlgebra

open Finset Matrix
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (children internalNodes)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The tree as a hierarchy -/

/-- **Tree-induced rates: most recent common ancestor.** Let $H$ be the hierarchy of a rooted tree
whose leaves are the states $X$: the set of its clusters, the sets of leaves below its vertices. The
most recent common ancestor $\mathrm{mrca}(x, y)$ of two states $x$ and $y$, represented by its
cluster, is the intersection of all the clusters of $H$ that contain both $x$ and $y$.

Source: introduced here, for the most recent common ancestor in M. Hendriksen and J. A. Shore,
"Phylosymmetric algebras: mathematical properties of a new tool in phylogenetics", Bulletin of
Mathematical Biology 82 (2020), 151, https://doi.org/10.1007/s11538-020-00832-w; numbering of
arXiv:2009.11599v1 (2020) (the version read), Section 2, where it is taken in a rooted tree. -/
def mrca (H : Finset (Finset X)) (x y : X) : Finset X :=
  univ.filter fun z => ∀ C ∈ H, x ∈ C → y ∈ C → z ∈ C

section Hierarchy

variable {H : Finset (Finset X)}

theorem mem_mrca {x y z : X} : z ∈ mrca H x y ↔ ∀ C ∈ H, x ∈ C → y ∈ C → z ∈ C := by
  simp [mrca]

theorem left_mem_mrca (x y : X) : x ∈ mrca H x y := mem_mrca.2 fun _ _ hx _ => hx

theorem right_mem_mrca (x y : X) : y ∈ mrca H x y := mem_mrca.2 fun _ _ _ hy => hy

theorem mrca_subset {x y : X} {C : Finset X} (hC : C ∈ H) (hx : x ∈ C) (hy : y ∈ C) :
    mrca H x y ⊆ C := fun _ hz => mem_mrca.1 hz C hC hx hy

theorem mrca_comm (x y : X) : mrca H x y = mrca H y x := by
  ext z
  simp only [mem_mrca]
  exact ⟨fun h C hC hy hx => h C hC hx hy, fun h C hC hx hy => h C hC hy hx⟩

-- Two clusters of a hierarchy that share a state are nested.
omit [DecidableEq X] in
theorem nested_of_mem (hH : IsHierarchy univ H) {C D : Finset X} (hC : C ∈ H) (hD : D ∈ H)
    {x : X} (hxC : x ∈ C) (hxD : x ∈ D) : C ⊆ D ∨ D ⊆ C := by
  rcases hH.2.2.2 C hC D hD with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (Finset.disjoint_left.1 h hxC) (not_not.2 hxD)

theorem mrca_mem (hH : IsHierarchy univ H) (x y : X) : mrca H x y ∈ H := by
  set F := H.filter fun C => x ∈ C ∧ y ∈ C with hF
  have hne : F.Nonempty := ⟨univ, by simp [hF, hH.1]⟩
  obtain ⟨m, hmF, hmin⟩ := F.exists_min_image Finset.card hne
  have hm : m ∈ H ∧ x ∈ m ∧ y ∈ m := by simpa [hF] using hmF
  have hsub : ∀ C ∈ H, x ∈ C → y ∈ C → m ⊆ C := by
    intro C hC hx hy
    rcases nested_of_mem hH hm.1 hC hm.2.1 hx with h | h
    · exact h
    · have hCm : m.card ≤ C.card := hmin C (by simp [hF, hC, hx, hy])
      exact (Finset.eq_of_subset_of_card_le h hCm).symm ▸ subset_refl _
  have : mrca H x y = m := by
    apply Finset.Subset.antisymm (mrca_subset hm.1 hm.2.1 hm.2.2)
    intro z hz
    exact mem_mrca.2 fun C hC hx hy => hsub C hC hx hy hz
  rw [this]
  exact hm.1

-- The most recent common ancestor is characterized as the smallest cluster containing both.
theorem mrca_eq_of {x y : X} {C : Finset X} (hC : C ∈ H) (hx : x ∈ C) (hy : y ∈ C)
    (hmin : ∀ D ∈ H, x ∈ D → y ∈ D → C ⊆ D) : mrca H x y = C :=
  Finset.Subset.antisymm (mrca_subset hC hx hy) fun _ hz => mem_mrca.2 fun D hD hxD hyD =>
    hmin D hD hxD hyD hz

omit [Fintype X] in
private theorem mem_children {C E : Finset X} :
    E ∈ children H C ↔ E ∈ H ∧ E ⊂ C ∧ ∀ F ∈ H, E ⊂ F → ¬ F ⊂ C := by
  rw [Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories.mem_children]
  constructor
  · rintro ⟨hE, hEC, h⟩
    exact ⟨hE, hEC, fun F hF hEF hFC => hEF.ne (h F hF hFC hEF.subset).symm⟩
  · rintro ⟨hE, hEC, h⟩
    refine ⟨hE, hEC, fun F hF hFC hEF => ?_⟩
    by_contra hne
    exact h F hF (Finset.ssubset_iff_subset_ne.2 ⟨hEF, Ne.symm hne⟩) hFC

omit [Fintype X] [DecidableEq X] in
theorem mem_internal {C : Finset X} : C ∈ internalNodes H ↔ C ∈ H ∧ 2 ≤ C.card := by
  rw [Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories.mem_internalNodes]
  exact and_congr_right fun _ => Nat.lt_iff_add_one_le

-- Every cluster strictly contained in a cluster `C` lies in a child of `C`.
omit [Fintype X] in
theorem exists_child {D C : Finset X} (hD : D ∈ H) (hDC : D ⊂ C) :
    ∃ E ∈ children H C, D ⊆ E := by
  set F := H.filter fun G => D ⊆ G ∧ G ⊂ C with hF
  have hne : F.Nonempty := ⟨D, by simp [hF, hD, hDC]⟩
  obtain ⟨E, hEF, hmax⟩ := F.exists_max_image Finset.card hne
  have hE : E ∈ H ∧ D ⊆ E ∧ E ⊂ C := by simpa [hF] using hEF
  refine ⟨E, mem_children.2 ⟨hE.1, hE.2.2, fun G hG hEG hGC => ?_⟩, hE.2.1⟩
  have := hmax G (by simp [hF, hG, hE.2.1.trans hEG.subset, hGC])
  exact absurd (Finset.card_lt_card hEG) (not_lt.2 this)

-- Distinct children of a cluster are disjoint.
theorem disjoint_of_mem_children (hH : IsHierarchy univ H) {C E₁ E₂ : Finset X}
    (h₁ : E₁ ∈ children H C) (h₂ : E₂ ∈ children H C) (hne : E₁ ≠ E₂) : Disjoint E₁ E₂ := by
  rw [mem_children] at h₁ h₂
  rcases hH.2.2.2 E₁ h₁.1 E₂ h₂.1 with h | h | h
  · exact absurd h₂.2.1 (h₁.2.2 E₂ h₂.1 (Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩))
  · exact absurd h₁.2.1 (h₂.2.2 E₁ h₁.1 (Finset.ssubset_iff_subset_ne.2 ⟨h, hne.symm⟩))
  · exact h

theorem eq_of_mem_children (hH : IsHierarchy univ H) {C E₁ E₂ : Finset X}
    (h₁ : E₁ ∈ children H C) (h₂ : E₂ ∈ children H C) {x : X} (hx₁ : x ∈ E₁) (hx₂ : x ∈ E₂) :
    E₁ = E₂ := by
  by_contra hne
  exact Finset.disjoint_left.1 (disjoint_of_mem_children hH h₁ h₂ hne) hx₁ hx₂

omit [Fintype X] in
theorem subset_of_mem_children {C E : Finset X} (h : E ∈ children H C) : E ⊆ C :=
  (mem_children.1 h).2.1.subset

omit [Fintype X] in
theorem mem_of_mem_children {C E : Finset X} (h : E ∈ children H C) : E ∈ H :=
  (mem_children.1 h).1

-- Every state of a cluster with at least two states lies in a child of it.
theorem exists_child_mem (hH : IsHierarchy univ H) {C : Finset X} (hC : 2 ≤ C.card) {x : X}
    (hx : x ∈ C) : ∃ E ∈ children H C, x ∈ E := by
  have hxs : ({x} : Finset X) ∈ H := hH.2.2.1 x (mem_univ x)
  have hsub : ({x} : Finset X) ⊂ C := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hx, fun h => ?_⟩
    rw [← h, Finset.card_singleton] at hC
    omega
  obtain ⟨E, hE, hxE⟩ := exists_child hxs hsub
  exact ⟨E, hE, Finset.singleton_subset_iff.1 hxE⟩

-- `mrca x y = C` exactly when `x, y ∈ C` and no child of `C` contains both.
theorem mrca_eq_iff (hH : IsHierarchy univ H) {C : Finset X} (hC : C ∈ H) {x y : X} :
    mrca H x y = C ↔ x ∈ C ∧ y ∈ C ∧ ∀ E ∈ children H C, ¬ (x ∈ E ∧ y ∈ E) := by
  constructor
  · rintro rfl
    refine ⟨left_mem_mrca x y, right_mem_mrca x y, fun E hE ⟨hxE, hyE⟩ => ?_⟩
    have h1 : mrca H x y ⊆ E := mrca_subset (mem_of_mem_children hE) hxE hyE
    exact (mem_children.1 hE).2.1.not_subset h1
  · rintro ⟨hx, hy, hno⟩
    have hsub := mrca_subset hC hx hy
    by_contra hne
    obtain ⟨E, hE, hmE⟩ := exists_child (mrca_mem hH x y)
      (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
    exact hno E hE ⟨hmE (left_mem_mrca x y), hmE (right_mem_mrca x y)⟩

theorem two_le_card_mrca {x y : X} (hxy : x ≠ y) : 2 ≤ (mrca H x y).card := by
  have : ({x, y} : Finset X) ⊆ mrca H x y := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact left_mem_mrca _ _
    · rw [Finset.mem_singleton.1 hz]; exact right_mem_mrca _ _
  calc 2 = ({x, y} : Finset X).card := (Finset.card_pair hxy).symm
    _ ≤ _ := Finset.card_le_card this

theorem mrca_mem_internal (hH : IsHierarchy univ H) {x y : X} (hxy : x ≠ y) :
    mrca H x y ∈ internalNodes H :=
  mem_internal.2 ⟨mrca_mem hH x y, two_le_card_mrca hxy⟩

end Hierarchy

/-! ### Mrca graphs and their matrices -/

-- The mrca graph of the vertex with cluster `C`: `x ≠ y` are adjacent when `mrca(x, y) = C`.
def vertexGraph (H : Finset (Finset X)) (C : Finset X) : SimpleGraph X where
  Adj x y := x ≠ y ∧ mrca H x y = C
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [mrca_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (H : Finset (Finset X)) (C : Finset X) : DecidableRel (vertexGraph H C).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ mrca H x y = C))

/-- **Tree-induced rates: the α-mrca graph.** Let $H$ be the hierarchy of a rooted tree whose leaves
are the states $X$, with a rate $\omega(u)$ at each vertex $u$, given as a function of the cluster
of $u$. For a real number $\alpha$, the α-mrca graph $G_\alpha$ is the graph on $X$ with an edge
$\{x, y\}$ exactly when $x \ne y$ and the rate at the most recent common ancestor of $x$ and $y$ is
$\alpha$.

Source: M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new
tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151,
https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read), Section 3, Definition 5. -/
def rateGraph (H : Finset (Finset X)) (ω : Finset X → ℝ) (α : ℝ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ω (mrca H x y) = α
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [mrca_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (H : Finset (Finset X)) (ω : Finset X → ℝ) (α : ℝ) :
    DecidableRel (rateGraph H ω α).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ω (mrca H x y) = α))

/-- **Tree-induced rates: the rate matrix of a rate.** Let $H$ be the hierarchy of a rooted tree
whose leaves are the states $X$, with rates $\omega$ at its vertices. For a real number $\alpha$,
the matrix $Q_\alpha = -L(G_\alpha) = A(G_\alpha) - D(G_\alpha)$ is minus the Laplacian of the
α-mrca graph $G_\alpha$, where $A$ is the adjacency matrix and $D$ the diagonal matrix of the
degrees.

Source: M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new
tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151,
https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read), Section 2 (the rate matrix $Q_\alpha$) and Section 3, Definition 6 and Theorem 2
($Q_\alpha = -L(G_\alpha)$). -/
noncomputable def rateMatrix (H : Finset (Finset X)) (ω : Finset X → ℝ) (α : ℝ) : Matrix X X ℝ :=
  -(rateGraph H ω α).lapMatrix ℝ

-- The rates `ω(u)` of the non-leaf vertices `u`.
noncomputable def rates (H : Finset (Finset X)) (ω : Finset X → ℝ) : Finset ℝ :=
  (internalNodes H).image ω

/-- **Tree-induced rates: the rate matrix of the model.** Let $H$ be the hierarchy of a rooted tree
whose leaves are the states $X$, with rates $\omega$ at its vertices. The rate matrix $Q$ of the
model has entry $Q_{xy} = \omega(\mathrm{mrca}(x, y))$, the rate at the most recent common ancestor
of $x$ and $y$, for states $x \ne y$, and each diagonal entry is minus the sum of the other entries
of its row.

Source: M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new
tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151,
https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read): the rate of change between two states is the rate at their most recent common ancestor
(Abstract and Section 1), and the diagonal entries are chosen to give zero row sums (Section 2,
Example 1). -/
noncomputable def modelRateMatrix (H : Finset (Finset X)) (ω : Finset X → ℝ) : Matrix X X ℝ :=
  fun x y => if x = y then -∑ z ∈ univ.erase x, ω (mrca H x z) else ω (mrca H x y)

/-- **Phylosymmetric algebra of a tree with rates.** Let $H$ be the hierarchy of a rooted tree whose
leaves are the states $X$, with rates $\omega$ at its vertices. Its phylosymmetric algebra
$\mathcal Q_{\mathcal T} = \operatorname{span}_{\mathbb R}\{Q_\alpha\}$ is the real span of the rate
matrices $Q_\alpha$ of the rates $\alpha$ of its non-leaf vertices.

Source: M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new
tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151,
https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read), Section 4, Definition 7, and Section 5, Definition 10, which writes the matrix set of a tree
as the real span of its rate matrices. -/
noncomputable def phylosymmetricAlgebra (H : Finset (Finset X)) (ω : Finset X → ℝ) :
    Submodule ℝ (Matrix X X ℝ) :=
  Submodule.span ℝ (rateMatrix H ω '' (rates H ω : Set ℝ))

-- The matrix `-L(G_C)` of the mrca graph of the vertex with cluster `C`.
private def vmat (H : Finset (Finset X)) (C : Finset X) : Matrix X X ℝ :=
  -(vertexGraph H C).lapMatrix ℝ

section Matrices

variable {H : Finset (Finset X)}

private theorem neg_lapMatrix_apply_of_ne (G : SimpleGraph X) [DecidableRel G.Adj] {x y : X}
    (hxy : x ≠ y) : (-G.lapMatrix ℝ) x y = if G.Adj x y then 1 else 0 := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, diagonal_apply_ne _ hxy,
    SimpleGraph.adjMatrix_apply]

private theorem neg_lapMatrix_apply_self (G : SimpleGraph X) [DecidableRel G.Adj] (x : X) :
    (-G.lapMatrix ℝ) x x = -(G.degree x : ℝ) := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]

private theorem neg_lapMatrix_mulVec_one (G : SimpleGraph X) [DecidableRel G.Adj] :
    (-G.lapMatrix ℝ) *ᵥ 1 = 0 := by
  rw [neg_mulVec, SimpleGraph.lapMatrix_mulVec_one_eq_zero, neg_zero]

private theorem neg_lapMatrix_transpose (G : SimpleGraph X) [DecidableRel G.Adj] :
    (-G.lapMatrix ℝ)ᵀ = -G.lapMatrix ℝ := by
  rw [transpose_neg, (SimpleGraph.isSymm_lapMatrix (R := ℝ) G).eq]

-- The matrix `-L(K_S)`: minus the Laplacian of the complete graph on `S`.
private def cmat (S : Finset X) : Matrix X X ℝ :=
  -(SimpleGraph.completeOn S).lapMatrix ℝ

private theorem cmat_apply (S : Finset X) (x y : X) :
    cmat S x y = (if x ∈ S ∧ y ∈ S then 1 else 0) - if x = y ∧ x ∈ S then (S.card : ℝ) else 0 := by
  rw [cmat, Matrix.neg_apply, SimpleGraph.lapMatrix_completeOn_apply]
  ring

private theorem cmat_mul_cmat_of_subset {S T : Finset X} (h : S ⊆ T) :
    cmat S * cmat T = -(T.card : ℝ) • cmat S := by
  rw [cmat, cmat, neg_mul_neg, (SimpleGraph.lapMatrix_completeOn_mul_of_subset h).1]
  module

private theorem cmat_mul_cmat_of_subset' {S T : Finset X} (h : S ⊆ T) :
    cmat T * cmat S = -(T.card : ℝ) • cmat S := by
  rw [cmat, cmat, neg_mul_neg, (SimpleGraph.lapMatrix_completeOn_mul_of_subset h).2]
  module

private theorem cmat_mul_cmat_of_disjoint {S T : Finset X} (h : Disjoint S T) :
    cmat S * cmat T = 0 := by
  rw [cmat, cmat, neg_mul_neg, SimpleGraph.lapMatrix_completeOn_mul_of_disjoint h]

private theorem cmat_mulVec_one (S : Finset X) : cmat S *ᵥ 1 = 0 :=
  neg_lapMatrix_mulVec_one _

private theorem vmat_apply_of_ne {C : Finset X} {x y : X} (hxy : x ≠ y) :
    vmat H C x y = if mrca H x y = C then 1 else 0 := by
  rw [vmat, neg_lapMatrix_apply_of_ne _ hxy]
  simp [vertexGraph, hxy]

private theorem vmat_mulVec_one (C : Finset X) : vmat H C *ᵥ 1 = 0 :=
  neg_lapMatrix_mulVec_one _

private theorem vmat_transpose (C : Finset X) : (vmat H C)ᵀ = vmat H C :=
  neg_lapMatrix_transpose _

private theorem sum_cmat_mulVec_one (s : Finset (Finset X)) :
    (∑ E ∈ s, cmat E) *ᵥ 1 = 0 := by
  rw [Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun E _ => cmat_mulVec_one E

-- The decomposition `-L(G_C) = -L(K_C) + ∑_E L(K_E)` over the children `E` of `C`.
private theorem vmat_eq (hH : IsHierarchy univ H) {C : Finset X} (hC : C ∈ H) :
    vmat H C = cmat C - ∑ E ∈ children H C, cmat E := by
  refine eq_of_offDiag_of_mulVec_one (vmat_mulVec_one C) ?_ fun x y hxy => ?_
  · rw [sub_mulVec, cmat_mulVec_one, sum_cmat_mulVec_one, sub_zero]
  rw [vmat_apply_of_ne hxy, Matrix.sub_apply, Matrix.sum_apply]
  have hc : ∀ S : Finset X, cmat S x y = if x ∈ S ∧ y ∈ S then 1 else 0 := fun S => by
    simp [cmat_apply, hxy]
  simp only [hc]
  rw [Finset.sum_boole]
  by_cases hex : ∃ E ∈ children H C, x ∈ E ∧ y ∈ E
  · obtain ⟨E, hE, hxE, hyE⟩ := hex
    have hcard : ((children H C).filter fun E => x ∈ E ∧ y ∈ E) = {E} := by
      ext E'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hE', hx', _⟩ => eq_of_mem_children hH hE' hE hx' hxE,
        fun h => h ▸ ⟨hE, hxE, hyE⟩⟩
    have hne : mrca H x y ≠ C := fun h => ((mrca_eq_iff hH hC).1 h).2.2 E hE ⟨hxE, hyE⟩
    have hxC := subset_of_mem_children hE hxE
    have hyC := subset_of_mem_children hE hyE
    simp [hcard, hne, hxC, hyC]
  · push Not at hex
    have hcard : ((children H C).filter fun E => x ∈ E ∧ y ∈ E) = ∅ := by
      ext E'
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hE' hx' hy' => hex E' hE' hx' hy'
    rw [hcard, Finset.card_empty, Nat.cast_zero, sub_zero]
    by_cases hxy' : x ∈ C ∧ y ∈ C
    · have : mrca H x y = C := (mrca_eq_iff hH hC).2
        ⟨hxy'.1, hxy'.2, fun E hE ⟨hxE, hyE⟩ => hex E hE hxE hyE⟩
      simp [this, hxy']
    · have : mrca H x y ≠ C := fun h => hxy' ⟨h ▸ left_mem_mrca x y, h ▸ right_mem_mrca x y⟩
      simp [this, hxy']

-- The decomposition `-L(K_S) = ∑_F -L(G_F)` over the clusters `F ⊆ S`.
private theorem cmat_eq_sum (hH : IsHierarchy univ H) {S : Finset X} (hS : S ∈ H) :
    cmat S = ∑ F ∈ H.filter (· ⊆ S), vmat H F := by
  refine eq_of_offDiag_of_mulVec_one (cmat_mulVec_one S) ?_ fun x y hxy => ?_
  · rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun F _ => vmat_mulVec_one F
  rw [Matrix.sum_apply]
  simp only [vmat_apply_of_ne hxy]
  rw [Finset.sum_ite_eq]
  have hmem : mrca H x y ∈ H.filter (· ⊆ S) ↔ x ∈ S ∧ y ∈ S := by
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.2 (left_mem_mrca x y), h.2 (right_mem_mrca x y)⟩,
      fun h => ⟨mrca_mem hH x y, mrca_subset hS h.1 h.2⟩⟩
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [cmat_apply, hxy, hx, hy, hmem]

private theorem vmat_eq_zero_of_card_le_one {C : Finset X} (hC : C.card ≤ 1) : vmat H C = 0 := by
  refine eq_of_offDiag_of_mulVec_one (vmat_mulVec_one C) (zero_mulVec _) fun x y hxy => ?_
  rw [vmat_apply_of_ne hxy]
  have := two_le_card_mrca (H := H) hxy
  have hne : mrca H x y ≠ C := fun h => by rw [h] at this; omega
  simp [hne]

private theorem cmat_mul_vmat_of_subset (hH : IsHierarchy univ H) {D T : Finset X} (hD : D ∈ H)
    (h : D ⊆ T) : cmat T * vmat H D = -(T.card : ℝ) • vmat H D := by
  rw [vmat_eq hH hD, mul_sub, Finset.mul_sum, cmat_mul_cmat_of_subset' h, smul_sub,
    Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun E hE =>
    cmat_mul_cmat_of_subset' ((subset_of_mem_children hE).trans h)

private theorem cmat_mul_vmat_of_disjoint (hH : IsHierarchy univ H) {D T : Finset X} (hD : D ∈ H)
    (h : Disjoint T D) : cmat T * vmat H D = 0 := by
  rw [vmat_eq hH hD, mul_sub, Finset.mul_sum, cmat_mul_cmat_of_disjoint h,
    Finset.sum_eq_zero fun E hE => cmat_mul_cmat_of_disjoint
      (Finset.disjoint_of_subset_right (subset_of_mem_children hE) h), sub_zero]

-- Products of the matrices of nested vertices: the child `E` of `C` that contains `D`.
private theorem vmat_mul_vmat_of_child (hH : IsHierarchy univ H) {C D E : Finset X} (hC : C ∈ H)
    (hD : D ∈ H) (hE : E ∈ children H C) (hDE : D ⊆ E) :
    vmat H C * vmat H D = ((E.card : ℝ) - C.card) • vmat H D := by
  rw [vmat_eq hH hC, sub_mul, Finset.sum_mul, cmat_mul_vmat_of_subset hH hD
    (hDE.trans (subset_of_mem_children hE)), Finset.sum_eq_single E
    (fun E' hE' hne => cmat_mul_vmat_of_disjoint hH hD
      (Finset.disjoint_of_subset_right hDE (disjoint_of_mem_children hH hE' hE hne)))
    (fun h => absurd hE h), cmat_mul_vmat_of_subset hH hD hDE]
  module

private theorem vmat_mul_vmat_of_disjoint (hH : IsHierarchy univ H) {C D : Finset X}
    (hC : C ∈ H) (hD : D ∈ H) (h : Disjoint C D) : vmat H C * vmat H D = 0 := by
  rw [vmat_eq hH hC, sub_mul, Finset.sum_mul, cmat_mul_vmat_of_disjoint hH hD h,
    Finset.sum_eq_zero fun E hE => cmat_mul_vmat_of_disjoint hH hD
      (Finset.disjoint_of_subset_left (subset_of_mem_children hE) h), sub_zero]

private theorem vmat_mul_vmat_symm (C D : Finset X) :
    vmat H D * vmat H C = (vmat H C * vmat H D)ᵀ := by
  rw [transpose_mul, vmat_transpose, vmat_transpose]

private theorem vmat_mul_self (hH : IsHierarchy univ H) {C : Finset X} (hC : C ∈ H) :
    vmat H C * vmat H C =
      -(C.card : ℝ) • vmat H C + ∑ E ∈ children H C, ((C.card : ℝ) - E.card) • cmat E := by
  have hE : ∀ E ∈ children H C, cmat E * vmat H C = ((E.card : ℝ) - C.card) • cmat E := by
    intro E hE
    rw [vmat_eq hH hC, mul_sub, Finset.mul_sum, cmat_mul_cmat_of_subset (subset_of_mem_children hE),
      Finset.sum_eq_single E (fun E' hE' hne => cmat_mul_cmat_of_disjoint
        (disjoint_of_mem_children hH hE hE' (Ne.symm hne))) (fun h => absurd hE h),
      cmat_mul_cmat_of_subset (subset_refl E)]
    module
  conv_lhs => enter [1]; rw [vmat_eq hH hC]
  rw [sub_mul, Finset.sum_mul, cmat_mul_vmat_of_subset hH hC (subset_refl C),
    Finset.sum_congr rfl hE, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun E _ => by module

end Matrices

section Rates

variable {H : Finset (Finset X)} {ω : Finset X → ℝ}

private theorem rateMatrix_apply_of_ne {α : ℝ} {x y : X} (hxy : x ≠ y) :
    rateMatrix H ω α x y = if ω (mrca H x y) = α then 1 else 0 := by
  rw [rateMatrix, neg_lapMatrix_apply_of_ne _ hxy]
  simp [rateGraph, hxy]

theorem rateMatrix_mulVec_one (α : ℝ) : rateMatrix H ω α *ᵥ 1 = 0 :=
  neg_lapMatrix_mulVec_one _

theorem rateMatrix_transpose (α : ℝ) : (rateMatrix H ω α)ᵀ = rateMatrix H ω α :=
  neg_lapMatrix_transpose _

-- `Q_α` is the sum of the matrices of the non-leaf vertices of rate `α`.
private theorem rateMatrix_eq_sum (hH : IsHierarchy univ H) (α : ℝ) :
    rateMatrix H ω α = ∑ C ∈ (internalNodes H).filter (fun C => ω C = α), vmat H C := by
  refine eq_of_offDiag_of_mulVec_one (rateMatrix_mulVec_one α) ?_ fun x y hxy => ?_
  · rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun C _ => vmat_mulVec_one C
  rw [rateMatrix_apply_of_ne hxy, Matrix.sum_apply]
  simp only [vmat_apply_of_ne hxy]
  rw [Finset.sum_ite_eq]
  have hm := mrca_mem_internal hH hxy
  by_cases hα : ω (mrca H x y) = α <;> simp [hα, hm]

private theorem rateMatrix_eq_vmat (hH : IsHierarchy univ H) (hω : Set.InjOn ω ↑(internalNodes H))
    {C : Finset X} (hC : C ∈ internalNodes H) : rateMatrix H ω (ω C) = vmat H C := by
  rw [rateMatrix_eq_sum hH]
  have : (internalNodes H).filter (fun D => ω D = ω C) = {C} := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hω h.1 hC h.2, fun h => by subst h; exact ⟨hC, rfl⟩⟩
  rw [this, Finset.sum_singleton]

private theorem rateGraph_eq_vertexGraph (hH : IsHierarchy univ H)
    (hω : Set.InjOn ω ↑(internalNodes H)) {C : Finset X} (hC : C ∈ internalNodes H) :
    rateGraph H ω (ω C) = vertexGraph H C := by
  ext x y
  simp only [rateGraph, vertexGraph]
  exact ⟨fun h => ⟨h.1, hω (mrca_mem_internal hH h.1) hC h.2⟩, fun h => ⟨h.1, h.2 ▸ rfl⟩⟩

/-- **Tree-induced rates: the $\alpha$-mrca graph is complete multipartite below its vertex.** Let
$H$ be the hierarchy of a rooted tree whose leaves are the states $X$, with a different rate at each
non-leaf vertex, and let $u$ be a non-leaf vertex with cluster $C$ and rate $\alpha$. Then every
state of $C$ lies in exactly one child of $u$, and the α-mrca graph $G_\alpha$ has an edge
$\{x, y\}$ exactly when $x$ and $y$ lie in different children of $u$: $G_\alpha$ is the complete
multipartite graph on the leaves below $u$, with one part per child of $u$, plus isolated vertices.

Source: M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new
tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151,
https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read), Section 3, proof of Theorem 1 and the remark after Definition 5. -/
theorem rateGraph_adj_iff_mem_children (hH : IsHierarchy univ H)
    (hω : Set.InjOn ω ↑(internalNodes H)) {C : Finset X} (hC : C ∈ internalNodes H) :
    (∀ x ∈ C, ∃! E, E ∈ children H C ∧ x ∈ E) ∧
      ∀ x y, (rateGraph H ω (ω C)).Adj x y ↔
        ∃ E₁ ∈ children H C, ∃ E₂ ∈ children H C, E₁ ≠ E₂ ∧ x ∈ E₁ ∧ y ∈ E₂ := by
  have hC' := mem_internal.1 hC
  refine ⟨fun x hx => ?_, fun x y => ?_⟩
  · obtain ⟨E, hE, hxE⟩ := exists_child_mem hH hC'.2 hx
    exact ⟨E, ⟨hE, hxE⟩, fun E' hE' => eq_of_mem_children hH hE'.1 hE hE'.2 hxE⟩
  rw [rateGraph_eq_vertexGraph hH hω hC]
  change x ≠ y ∧ mrca H x y = C ↔ _
  rw [mrca_eq_iff hH hC'.1]
  constructor
  · rintro ⟨hxy, hx, hy, hno⟩
    obtain ⟨E₁, hE₁, hxE₁⟩ := exists_child_mem hH hC'.2 hx
    obtain ⟨E₂, hE₂, hyE₂⟩ := exists_child_mem hH hC'.2 hy
    refine ⟨E₁, hE₁, E₂, hE₂, fun h => hno E₁ hE₁ ⟨hxE₁, h ▸ hyE₂⟩, hxE₁, hyE₂⟩
  · rintro ⟨E₁, hE₁, E₂, hE₂, hne, hxE₁, hyE₂⟩
    refine ⟨fun h => hne (eq_of_mem_children hH hE₁ hE₂ hxE₁ (h ▸ hyE₂)),
      subset_of_mem_children hE₁ hxE₁, subset_of_mem_children hE₂ hyE₂, fun E hE ⟨hxE, hyE⟩ => ?_⟩
    exact hne ((eq_of_mem_children hH hE hE₁ hxE hxE₁).symm.trans
      (eq_of_mem_children hH hE hE₂ hyE hyE₂))

/-- **Phylosymmetric algebra: products of the rate matrices of nested vertices.** Let $H$ be the
hierarchy of a rooted tree whose leaves are the states $X$, with a different rate at each non-leaf
vertex, and let $u$ and $v$ be non-leaf vertices with clusters $C$ and $D$ and rates $\alpha$ and
$\beta$. If $v$ is a descendant of the child of $u$ with cluster $E$, so that the subtree
$T^\alpha_\beta$ at that child has $|E|$ leaves and the subtree $T^\alpha$ at $u$ has $|C|$ leaves,
then $Q_\alpha Q_\beta = (|T^\alpha_\beta| - |T^\alpha|) Q_\beta = Q_\beta Q_\alpha$.

Source: M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new
tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151,
https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read), Section 4, Definition 9 and Theorem 6. -/
theorem rateMatrix_mul_of_subset_child (hH : IsHierarchy univ H)
    (hω : Set.InjOn ω ↑(internalNodes H)) {C D E : Finset X} (hC : C ∈ internalNodes H)
    (hD : D ∈ internalNodes H) (hE : E ∈ children H C) (hDE : D ⊆ E) :
    rateMatrix H ω (ω C) * rateMatrix H ω (ω D) =
        ((E.card : ℝ) - C.card) • rateMatrix H ω (ω D) ∧
      rateMatrix H ω (ω D) * rateMatrix H ω (ω C) =
        ((E.card : ℝ) - C.card) • rateMatrix H ω (ω D) := by
  rw [rateMatrix_eq_vmat hH hω hC, rateMatrix_eq_vmat hH hω hD]
  have h1 := vmat_mul_vmat_of_child hH (mem_internal.1 hC).1 (mem_internal.1 hD).1 hE hDE
  refine ⟨h1, ?_⟩
  rw [vmat_mul_vmat_symm, h1, transpose_smul, vmat_transpose]

-- Clusters of incomparable vertices of a hierarchy are disjoint.
omit [DecidableEq X] in
theorem disjoint_of_not_subset (hH : IsHierarchy univ H) {C D : Finset X} (hC : C ∈ H)
    (hD : D ∈ H) (hCD : ¬ C ⊆ D) (hDC : ¬ D ⊆ C) : Disjoint C D := by
  rcases hH.2.2.2 C hC D hD with h | h | h
  · exact absurd h hCD
  · exact absurd h hDC
  · exact h

/-- **Phylosymmetric algebra: products of rate matrices of incomparable vertices vanish.** Let $H$
be the hierarchy of a rooted tree whose leaves are the states $X$, with a different rate at each
non-leaf vertex, and let $u$ and $v$ be non-leaf vertices with rates $\alpha$ and $\beta$. If
neither of $u$ and $v$ is a descendant of the other, then $Q_\alpha Q_\beta = 0$.

Source: M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new
tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151,
https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read), Section 4, Definition 8 and Theorem 7. -/
theorem rateMatrix_mul_of_incomparable (hH : IsHierarchy univ H)
    (hω : Set.InjOn ω ↑(internalNodes H)) {C D : Finset X} (hC : C ∈ internalNodes H)
    (hD : D ∈ internalNodes H) (hCD : ¬ C ⊆ D) (hDC : ¬ D ⊆ C) :
    rateMatrix H ω (ω C) * rateMatrix H ω (ω D) = 0 := by
  rw [rateMatrix_eq_vmat hH hω hC, rateMatrix_eq_vmat hH hω hD]
  exact vmat_mul_vmat_of_disjoint hH (mem_internal.1 hC).1 (mem_internal.1 hD).1
    (disjoint_of_not_subset hH (mem_internal.1 hC).1 (mem_internal.1 hD).1 hCD hDC)

private theorem vmat_apply_self (hH : IsHierarchy univ H) {C E : Finset X} (hC : C ∈ H)
    (hE : E ∈ children H C) {x : X} (hx : x ∈ E) :
    vmat H C x x = (E.card : ℝ) - C.card := by
  rw [vmat_eq hH hC, Matrix.sub_apply, Matrix.sum_apply, cmat_apply]
  have hxC := subset_of_mem_children hE hx
  rw [Finset.sum_eq_single E (fun E' hE' hne => by
      have : x ∉ E' := fun h => hne (eq_of_mem_children hH hE' hE h hx)
      simp [cmat_apply, this]) (fun h => absurd hE h), cmat_apply]
  simp [hxC, hx]

private theorem vmat_apply_self_of_notMem (hH : IsHierarchy univ H) {C : Finset X} (hC : C ∈ H)
    {x : X} (hx : x ∉ C) : vmat H C x x = 0 := by
  rw [vmat_eq hH hC, Matrix.sub_apply, Matrix.sum_apply, cmat_apply,
    Finset.sum_eq_zero fun E hE => by
      have : x ∉ E := fun h => hx (subset_of_mem_children hE h)
      simp [cmat_apply, this]]
  simp [hx]

/-- **Phylosymmetric algebra: entries of the square of a rate matrix.** Let $H$ be the hierarchy of
a rooted tree whose leaves are the states $X$, with a different rate at each non-leaf vertex, let
$u$ be a non-leaf vertex with rate $\alpha$, let $|T^\alpha|$ be the number of leaves of the subtree
$T^\alpha$ at $u$, and let $d_i$ be the degree of the state $i$ in the α-mrca graph $G_\alpha$. Then
$(Q_\alpha^2)_{ii} = d_i (d_i + 1)$ for every state $i$; $(Q_\alpha^2)_{ij} = -|T^\alpha|$ when $i$
and $j$ lie in different parts of $G_\alpha$, that is in different children of $u$; and
$(Q_\alpha^2)_{ij} = d_i$ when $i \ne j$ lie in the same part, the same child of $u$.

Source: M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new
tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151,
https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read), Section 4, Theorem 5. -/
theorem rateMatrix_mul_self_apply (hH : IsHierarchy univ H) (hω : Set.InjOn ω ↑(internalNodes H))
    {C : Finset X} (hC : C ∈ internalNodes H) :
    (∀ i, (rateMatrix H ω (ω C) * rateMatrix H ω (ω C)) i i =
        ((rateGraph H ω (ω C)).degree i : ℝ) * ((rateGraph H ω (ω C)).degree i + 1)) ∧
      (∀ i j E₁ E₂, E₁ ∈ children H C → E₂ ∈ children H C → E₁ ≠ E₂ → i ∈ E₁ → j ∈ E₂ →
        (rateMatrix H ω (ω C) * rateMatrix H ω (ω C)) i j = -(C.card : ℝ)) ∧
      (∀ i j E, E ∈ children H C → i ∈ E → j ∈ E → i ≠ j →
        (rateMatrix H ω (ω C) * rateMatrix H ω (ω C)) i j =
          ((rateGraph H ω (ω C)).degree i : ℝ)) := by
  have hC' := mem_internal.1 hC
  have hdeg : ∀ i, ((rateGraph H ω (ω C)).degree i : ℝ) = -vmat H C i i := by
    intro i
    have h := neg_lapMatrix_apply_self (rateGraph H ω (ω C)) i
    rw [← rateMatrix, rateMatrix_eq_vmat hH hω hC] at h
    linarith
  simp only [hdeg, rateMatrix_eq_vmat hH hω hC, vmat_mul_self hH hC'.1, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine ⟨fun i => ?_, fun i j E₁ E₂ h₁ h₂ hne hi hj => ?_, fun i j E hE hi hj hij => ?_⟩
  · by_cases hiC : i ∈ C
    · obtain ⟨E, hE, hiE⟩ := exists_child_mem hH hC'.2 hiC
      rw [vmat_apply_self hH hC'.1 hE hiE, Finset.sum_eq_single E (fun E' hE' hne => by
        have : i ∉ E' := fun h => hne (eq_of_mem_children hH hE' hE h hiE)
        simp [cmat_apply, this]) (fun h => absurd hE h), cmat_apply]
      simp [hiE]
      ring
    · rw [vmat_apply_self_of_notMem hH hC'.1 hiC, Finset.sum_eq_zero fun E hE => by
        have : i ∉ E := fun h => hiC (subset_of_mem_children hE h)
        simp [cmat_apply, this]]
      simp
  · have hij : i ≠ j := fun h => hne (eq_of_mem_children hH h₁ h₂ hi (h ▸ hj))
    have hm : mrca H i j = C := (mrca_eq_iff hH hC'.1).2 ⟨subset_of_mem_children h₁ hi,
      subset_of_mem_children h₂ hj, fun E hE ⟨hiE, hjE⟩ => hne
        ((eq_of_mem_children hH hE h₁ hiE hi).symm.trans (eq_of_mem_children hH hE h₂ hjE hj))⟩
    rw [vmat_apply_of_ne hij, ite_eq_left hm, Finset.sum_eq_zero fun E hE => by
      have : ¬ (i ∈ E ∧ j ∈ E) := fun ⟨hiE, hjE⟩ => hne
        ((eq_of_mem_children hH hE h₁ hiE hi).symm.trans (eq_of_mem_children hH hE h₂ hjE hj))
      simp [cmat_apply, this, hij]]
    ring
  · have hm : mrca H i j ≠ C := fun h => ((mrca_eq_iff hH hC'.1).1 h).2.2 E hE ⟨hi, hj⟩
    rw [vmat_apply_of_ne hij, ite_eq_right hm, vmat_apply_self hH hC'.1 hE hi,
      Finset.sum_eq_single E (fun E' hE' hne => by
        have : i ∉ E' := fun h => hne (eq_of_mem_children hH hE' hE h hi)
        simp [cmat_apply, this]) (fun h => absurd hE h), cmat_apply]
    simp [hi, hj, hij]

end Rates

/-! ### The algebra -/

section Algebra

variable {H : Finset (Finset X)} {ω : Finset X → ℝ}

-- The span of the matrices of the non-leaf vertices.
private def vspan (H : Finset (Finset X)) : Submodule ℝ (Matrix X X ℝ) :=
  Submodule.span ℝ (vmat H '' ↑(internalNodes H))

private theorem vmat_mem_vspan {F : Finset X} (hF : F ∈ H) : vmat H F ∈ vspan H := by
  by_cases h : 2 ≤ F.card
  · exact Submodule.subset_span ⟨F, mem_internal.2 ⟨hF, h⟩, rfl⟩
  · rw [vmat_eq_zero_of_card_le_one (by omega)]
    exact zero_mem _

private theorem cmat_mem_vspan (hH : IsHierarchy univ H) {S : Finset X} (hS : S ∈ H) :
    cmat S ∈ vspan H := by
  rw [cmat_eq_sum hH hS]
  exact Submodule.sum_mem _ fun F hF => vmat_mem_vspan (Finset.mem_filter.1 hF).1

private theorem vmat_mul_self_mem (hH : IsHierarchy univ H) {C : Finset X} (hC : C ∈ H) :
    vmat H C * vmat H C ∈ vspan H := by
  rw [vmat_mul_self hH hC]
  exact add_mem (Submodule.smul_mem _ _ (vmat_mem_vspan hC)) (Submodule.sum_mem _ fun E hE =>
    Submodule.smul_mem _ _ (cmat_mem_vspan hH (mem_of_mem_children hE)))

private theorem vmat_mul_vmat_mem (hH : IsHierarchy univ H) {C D : Finset X} (hC : C ∈ H)
    (hD : D ∈ H) : vmat H C * vmat H D ∈ vspan H := by
  rcases hH.2.2.2 C hC D hD with h | h | h
  · by_cases hCD : C = D
    · subst hCD
      exact vmat_mul_self_mem hH hC
    · obtain ⟨E, hE, hCE⟩ := exists_child hC (Finset.ssubset_iff_subset_ne.2 ⟨h, hCD⟩)
      rw [vmat_mul_vmat_symm D C, vmat_mul_vmat_of_child hH hD hC hE hCE, transpose_smul,
        vmat_transpose]
      exact Submodule.smul_mem _ _ (vmat_mem_vspan hC)
  · by_cases hDC : D = C
    · subst hDC
      exact vmat_mul_self_mem hH hC
    · obtain ⟨E, hE, hDE⟩ := exists_child hD (Finset.ssubset_iff_subset_ne.2 ⟨h, hDC⟩)
      rw [vmat_mul_vmat_of_child hH hC hD hE hDE]
      exact Submodule.smul_mem _ _ (vmat_mem_vspan hD)
  · rw [vmat_mul_vmat_of_disjoint hH hC hD h]
    exact zero_mem _

-- A submodule spanned by a set whose products lie in it is closed under products.
omit [DecidableEq X] in
private theorem mul_mem_span_of {S : Set (Matrix X X ℝ)}
    (h : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ Submodule.span ℝ S) {A B : Matrix X X ℝ}
    (hA : A ∈ Submodule.span ℝ S) (hB : B ∈ Submodule.span ℝ S) :
    A * B ∈ Submodule.span ℝ S := by
  classical
  have hAB := Submodule.mul_mem_mul hA hB
  rw [Submodule.span_mul_span] at hAB
  refine Submodule.span_le.2 (fun C hC => ?_) hAB
  obtain ⟨A, hA, B, hB, rfl⟩ := Set.mem_mul.1 hC
  exact h A hA B hB

-- A submodule spanned by symmetric matrices consists of symmetric matrices.
omit [Fintype X] [DecidableEq X] in
private theorem transpose_of_mem_span {S : Set (Matrix X X ℝ)} (h : ∀ A ∈ S, Aᵀ = A)
    {A : Matrix X X ℝ} (hA : A ∈ Submodule.span ℝ S) : Aᵀ = A := by
  induction hA using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [transpose_add, hx, hy]
  | smul c x _ hx => rw [transpose_smul, hx]

private theorem rateMatrix_image_eq (hH : IsHierarchy univ H)
    (hω : Set.InjOn ω ↑(internalNodes H)) :
    rateMatrix H ω '' (rates H ω : Set ℝ) = vmat H '' ↑(internalNodes H) := by
  ext A
  simp only [Set.mem_image, Finset.mem_coe, rates, Finset.mem_image]
  constructor
  · rintro ⟨α, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C, hC, (rateMatrix_eq_vmat hH hω hC).symm⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨ω C, ⟨C, hC, rfl⟩, rateMatrix_eq_vmat hH hω hC⟩

private theorem phylosymmetricAlgebra_eq (hH : IsHierarchy univ H)
    (hω : Set.InjOn ω ↑(internalNodes H)) : phylosymmetricAlgebra H ω = vspan H := by
  rw [phylosymmetricAlgebra, vspan, rateMatrix_image_eq hH hω]

/-- **Phylosymmetric algebra: a commutative matrix algebra.** Let $H$ be the hierarchy of a rooted
tree whose leaves are the states $X$, with a different rate at each non-leaf vertex. Then its
phylosymmetric algebra $\mathcal Q_{\mathcal T}$ is closed under matrix multiplication, and any two
of its elements commute.

Source's version: stated there for binary trees; the results it rests on, Theorems 5–7 there, are
stated for every tree, and so is this one.

Source: M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new
tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151,
https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read), Section 4, Theorem 8 and its proof, with Lemma 1 of Section 2. -/
theorem mul_mem_phylosymmetricAlgebra (hH : IsHierarchy univ H)
    (hω : Set.InjOn ω ↑(internalNodes H)) {A B : Matrix X X ℝ} (hA : A ∈ phylosymmetricAlgebra H ω)
    (hB : B ∈ phylosymmetricAlgebra H ω) :
    A * B ∈ phylosymmetricAlgebra H ω ∧ A * B = B * A := by
  rw [phylosymmetricAlgebra_eq hH hω] at hA hB ⊢
  have hgen : ∀ A ∈ vmat H '' ↑(internalNodes H), ∀ B ∈ vmat H '' ↑(internalNodes H),
      A * B ∈ vspan H := by
    rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩
    exact vmat_mul_vmat_mem hH (mem_internal.1 hC).1 (mem_internal.1 hD).1
  have hsymm : ∀ A ∈ vmat H '' ↑(internalNodes H), Aᵀ = A := by
    rintro _ ⟨C, _, rfl⟩
    exact vmat_transpose C
  have hAB := mul_mem_span_of hgen hA hB
  refine ⟨hAB, ?_⟩
  have h := transpose_of_mem_span hsymm hAB
  rw [transpose_mul, transpose_of_mem_span hsymm hA, transpose_of_mem_span hsymm hB] at h
  exact h.symm

theorem modelRateMatrix_mulVec_one : modelRateMatrix H ω *ᵥ 1 = 0 := by
  ext x
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (mem_univ x)]
  have : ∀ y ∈ univ.erase x, modelRateMatrix H ω x y = ω (mrca H x y) := fun y hy => by
    simp [modelRateMatrix, (Finset.ne_of_mem_erase hy).symm]
  rw [Finset.sum_congr rfl this]
  simp [modelRateMatrix]

/-- **Tree-induced rates: the rate matrix of the model is $Q = \sum_\alpha \alpha Q_\alpha$.** Let
$H$ be the hierarchy of a rooted tree whose leaves are the states $X$, with rates $\omega$ at its
vertices. Then the rate matrix $Q$ of the model is $Q = \sum_\alpha \alpha Q_\alpha$, the sum over
the rates $\alpha$ of the non-leaf vertices.

Source: derived here, for the model and the rate matrices $Q_\alpha$ of M. Hendriksen and J. A.
Shore, "Phylosymmetric algebras: mathematical properties of a new tool in phylogenetics", Bulletin
of Mathematical Biology 82 (2020), 151, https://doi.org/10.1007/s11538-020-00832-w; numbering of
arXiv:2009.11599v1 (2020) (the version read), Section 1 and Section 2. -/
theorem modelRateMatrix_eq_sum (hH : IsHierarchy univ H) :
    modelRateMatrix H ω = ∑ α ∈ rates H ω, α • rateMatrix H ω α := by
  refine eq_of_offDiag_of_mulVec_one modelRateMatrix_mulVec_one ?_ fun x y hxy => ?_
  · rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun α _ => by rw [smul_mulVec, rateMatrix_mulVec_one, smul_zero]
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, rateMatrix_apply_of_ne hxy, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq]
  have hm : ω (mrca H x y) ∈ rates H ω :=
    Finset.mem_image_of_mem ω (mrca_mem_internal hH hxy)
  simp [modelRateMatrix, hxy, hm]

theorem modelRateMatrix_mem (hH : IsHierarchy univ H) :
    modelRateMatrix H ω ∈ phylosymmetricAlgebra H ω := by
  rw [modelRateMatrix_eq_sum hH]
  exact Submodule.sum_mem _ fun α hα =>
    Submodule.smul_mem _ α (Submodule.subset_span ⟨α, Finset.mem_coe.2 hα, rfl⟩)

-- The exponential series: `exp A - 1` is the sum of the terms of positive degree.
private theorem hasSum_exp_sub_one (A : Matrix X X ℝ) :
    HasSum (fun n : ℕ => ((n + 1).factorial⁻¹ : ℝ) • A ^ (n + 1)) (NormedSpace.exp A - 1) := by
  let _ : SeminormedRing (Matrix X X ℝ) := Matrix.linftyOpSemiNormedRing
  let _ : NormedRing (Matrix X X ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix X X ℝ) := Matrix.linftyOpNormedAlgebra
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul] at h1
  exact h1

/-- **Phylosymmetric algebra: the transition matrices lie in $I + \mathcal Q_{\mathcal T}$.** Let
$H$ be the hierarchy of a rooted tree whose leaves are the states $X$, with a different rate at each
non-leaf vertex, and let $Q$ be the rate matrix of the model. Then for every real number $t$, the
transition matrix $e^{tQ}$ lies in $I + \mathcal Q_{\mathcal T}$: $e^{tQ} - I$ belongs to the
phylosymmetric algebra $\mathcal Q_{\mathcal T}$.

Source: derived here, for the statement in M. Hendriksen and J. A. Shore, "Phylosymmetric algebras:
mathematical properties of a new tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020),
151, https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read), Section 1, attributed there to J. A. Shore (2015), that the transition matrices of a rate
matrix set that forms a matrix algebra $\mathcal Q$ are of the form $I + Q$ with $Q \in \mathcal Q$.
-/
theorem exp_smul_modelRateMatrix_sub_one_mem (hH : IsHierarchy univ H)
    (hω : Set.InjOn ω ↑(internalNodes H)) (t : ℝ) :
    NormedSpace.exp (t • modelRateMatrix H ω) - 1 ∈ phylosymmetricAlgebra H ω := by
  set A := t • modelRateMatrix H ω
  have hA : A ∈ phylosymmetricAlgebra H ω := Submodule.smul_mem _ t (modelRateMatrix_mem hH)
  have hpow : ∀ n : ℕ, A ^ (n + 1) ∈ phylosymmetricAlgebra H ω := by
    intro n
    induction n with
    | zero => simpa using hA
    | succ n ih =>
      rw [pow_succ]
      exact (mul_mem_phylosymmetricAlgebra hH hω ih hA).1
  have hclosed : IsClosed (phylosymmetricAlgebra H ω : Set (Matrix X X ℝ)) :=
    Submodule.isClosed_of_finiteDimensional _
  exact hclosed.mem_of_tendsto (hasSum_exp_sub_one A).tendsto_sum_nat
    (Filter.Eventually.of_forall fun n => Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (hpow k))

end Algebra

/-! ### Tree-induced graph sets -/

section GraphSets

/-- **Tree-induced graph set of a rooted tree.** Let $H$ be the hierarchy of a rooted tree whose
leaves are the states $X$. Its tree-induced graph set is the set of the mrca graphs of its non-leaf
vertices, where the mrca graph of a non-leaf vertex $u$ is the graph on $X$ with an edge $\{x, y\}$
exactly when $x \ne y$ and $u$ is the most recent common ancestor of $x$ and $y$.

Source: introduced here, for the tree-induced graph sets of M. Hendriksen and J. A. Shore,
"Phylosymmetric algebras: mathematical properties of a new tool in phylogenetics", Bulletin of
Mathematical Biology 82 (2020), 151, https://doi.org/10.1007/s11538-020-00832-w; numbering of
arXiv:2009.11599v1 (2020) (the version read), Section 3, which are defined there by properties of
their graphs (Definition 4), the set of mrca graphs of a tree being the tree-induced graph set of
that tree (Theorem 1 and the remark after Definition 5). -/
def treeInducedGraphSet (H : Finset (Finset X)) : Set (SimpleGraph X) :=
  vertexGraph H '' ↑(internalNodes H)

variable {H : Finset (Finset X)}

private theorem support_vertexGraph (hH : IsHierarchy univ H) {C : Finset X}
    (hC : C ∈ internalNodes H) : {x | ∃ y, (vertexGraph H C).Adj x y} = (C : Set X) := by
  have hC' := mem_internal.1 hC
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨y, _, hm⟩
    exact hm ▸ left_mem_mrca x y
  · intro hx
    obtain ⟨E, hE, hxE⟩ := exists_child_mem hH hC'.2 hx
    obtain ⟨y, hyC, hyE⟩ := Finset.exists_of_ssubset (mem_children.1 hE).2.1
    refine ⟨y, fun h => hyE (h ▸ hxE), (mrca_eq_iff hH hC'.1).2 ⟨hx, hyC, ?_⟩⟩
    rintro E' hE' ⟨hxE', hyE'⟩
    exact hyE (eq_of_mem_children hH hE' hE hxE' hxE ▸ hyE')

-- A hierarchy is determined by its tree-induced graph set.
private theorem mem_iff_treeInducedGraphSet (hH : IsHierarchy univ H) (C : Finset X) :
    C ∈ H ↔ (∃ x, C = {x}) ∨
      ∃ G ∈ treeInducedGraphSet H, (C : Set X) = {x | ∃ y, G.Adj x y} := by
  constructor
  · intro hC
    by_cases h2 : 2 ≤ C.card
    · refine Or.inr ⟨vertexGraph H C, ⟨C, mem_internal.2 ⟨hC, h2⟩, rfl⟩, ?_⟩
      rw [support_vertexGraph hH (mem_internal.2 ⟨hC, h2⟩)]
    · have hne := (hH.2.1 C hC).1
      have h1 : C.card = 1 := by have := hne.card_pos; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
      exact Or.inl ⟨x, hx⟩
  · rintro (⟨x, rfl⟩ | ⟨G, ⟨D, hD, rfl⟩, hCD⟩)
    · exact hH.2.2.1 x (mem_univ x)
    · rw [support_vertexGraph hH hD, Finset.coe_inj] at hCD
      exact hCD ▸ (mem_internal.1 hD).1

/-- **Tree-induced graph sets: hierarchies are in bijection with them.** The map sending a hierarchy
$H$ on the states $X$ to its tree-induced graph set is injective, so it is a bijection from the
hierarchies on $X$ onto the tree-induced graph sets of hierarchies on $X$: a tree-induced graph set
determines its hierarchy.

Source's version: there the bijection is onto the tree-induced graph sets defined by intrinsic
properties (Definition 4); here it is onto the tree-induced graph sets of hierarchies.

Source: M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new
tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151,
https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read), Section 3, Theorem 1 and its proof. -/
theorem treeInducedGraphSet_bijOn :
    Set.BijOn treeInducedGraphSet {H : Finset (Finset X) | IsHierarchy univ H}
      {S | ∃ H : Finset (Finset X), IsHierarchy univ H ∧ treeInducedGraphSet H = S} := by
  refine ⟨fun H hH => ⟨H, hH, rfl⟩, fun H₁ h₁ H₂ h₂ heq => ?_, fun S ⟨H, hH, hS⟩ => ⟨H, hH, hS⟩⟩
  ext C
  rw [mem_iff_treeInducedGraphSet h₁, mem_iff_treeInducedGraphSet h₂, heq]

end GraphSets

/-! ### Equal rates at two vertices -/

section EqualRates

variable {H : Finset (Finset X)}

-- The parent of a cluster other than `univ`.
private theorem exists_parent (hH : IsHierarchy univ H) {C : Finset X} (hC : C ∈ H)
    (hne : C ≠ univ) : ∃ p ∈ H, C ∈ children H p := by
  set F := H.filter (C ⊂ ·) with hF
  have hCu : C ⊂ univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ C, hne⟩
  have hFne : F.Nonempty := ⟨univ, by simp [hF, hH.1, hCu]⟩
  obtain ⟨p, hpF, hmin⟩ := F.exists_min_image Finset.card hFne
  have hp : p ∈ H ∧ C ⊂ p := by simpa [hF] using hpF
  refine ⟨p, hp.1, mem_children.2 ⟨hC, hp.2, fun G hG hCG hGp => ?_⟩⟩
  have := hmin G (by simp [hF, hG, hCG])
  exact absurd (Finset.card_lt_card hGp) (not_lt.2 this)

-- A cluster strictly containing a child contains its parent.
private theorem subset_of_mem_children_of_ssubset (hH : IsHierarchy univ H) {C p G : Finset X}
    (hp : C ∈ children H p) (hpH : p ∈ H) (hG : G ∈ H) (hCG : C ⊂ G) : p ⊆ G := by
  have hp' := mem_children.1 hp
  obtain ⟨x, hx⟩ := (hH.2.1 C hp'.1).1
  rcases nested_of_mem hH hG hpH (hCG.subset hx) (hp'.2.1.subset hx) with h | h
  · by_cases hGp : G = p
    · rw [hGp]
    · exact absurd (Finset.ssubset_iff_subset_ne.2 ⟨h, hGp⟩) (hp'.2.2 G hG hCG)
  · exact h

private theorem parent_unique (hH : IsHierarchy univ H) {C p q : Finset X}
    (hp : C ∈ children H p) (hpH : p ∈ H) (hq : C ∈ children H q) (hqH : q ∈ H) : p = q :=
  Finset.Subset.antisymm
    (subset_of_mem_children_of_ssubset hH hp hpH hqH (mem_children.1 hq).2.1)
    (subset_of_mem_children_of_ssubset hH hq hqH hpH (mem_children.1 hp).2.1)

private theorem exists_mrca_eq (hH : IsHierarchy univ H) {C : Finset X} (hC : C ∈ internalNodes H) :
    ∃ x y, x ≠ y ∧ mrca H x y = C := by
  obtain ⟨x, hx⟩ : C.Nonempty :=
    Finset.card_pos.1 (by have := (mem_internal.1 hC).2; omega)
  have : x ∈ {x | ∃ y, (vertexGraph H C).Adj x y} := by
    rw [support_vertexGraph hH hC]
    exact hx
  obtain ⟨y, hxy, hm⟩ := this
  exact ⟨x, y, hxy, hm⟩

private theorem vmat_comm (hH : IsHierarchy univ H) {C D : Finset X} (hC : C ∈ H) (hD : D ∈ H) :
    vmat H C * vmat H D = vmat H D * vmat H C := by
  rcases hH.2.2.2 C hC D hD with h | h | h
  · by_cases hCD : C = D
    · rw [hCD]
    · obtain ⟨E, hE, hCE⟩ := exists_child hC (Finset.ssubset_iff_subset_ne.2 ⟨h, hCD⟩)
      rw [vmat_mul_vmat_symm D C, vmat_mul_vmat_of_child hH hD hC hE hCE, transpose_smul,
        vmat_transpose]
  · by_cases hDC : D = C
    · rw [hDC]
    · obtain ⟨E, hE, hDE⟩ := exists_child hD (Finset.ssubset_iff_subset_ne.2 ⟨h, hDC⟩)
      rw [vmat_mul_vmat_symm C D, vmat_mul_vmat_of_child hH hC hD hE hDE, transpose_smul,
        vmat_transpose]
  · rw [vmat_mul_vmat_of_disjoint hH hC hD h, vmat_mul_vmat_of_disjoint hH hD hC h.symm]

-- The spanning set of the algebra when the vertices with clusters `u` and `v` share a rate.
private def pairSet (H : Finset (Finset X)) (u v : Finset X) : Set (Matrix X X ℝ) :=
  insert (vmat H u + vmat H v) (vmat H '' ↑(((internalNodes H).erase u).erase v))

private theorem pairSet_comm (u v : Finset X) : pairSet H u v = pairSet H v u := by
  rw [pairSet, pairSet, add_comm, Finset.erase_right_comm]

private theorem pair_mem_span (u v : Finset X) :
    vmat H u + vmat H v ∈ Submodule.span ℝ (pairSet H u v) :=
  Submodule.subset_span (Set.mem_insert _ _)

private theorem vmat_mem_span_pairSet {u v F : Finset X} (hF : F ∈ H) (hu : F ≠ u)
    (hv : F ≠ v) : vmat H F ∈ Submodule.span ℝ (pairSet H u v) := by
  by_cases h : 2 ≤ F.card
  · exact Submodule.subset_span (Set.mem_insert_of_mem _
      ⟨F, by simp [hu, hv, mem_internal, hF, h], rfl⟩)
  · rw [vmat_eq_zero_of_card_le_one (by omega)]
    exact zero_mem _

private theorem cmat_sub_vmat_mem_span_pairSet (hH : IsHierarchy univ H) {u v E : Finset X}
    (hE : E ∈ H) (hu : ¬ u ⊂ E) (hv : ¬ v ⊂ E) :
    cmat E - vmat H E ∈ Submodule.span ℝ (pairSet H u v) := by
  rw [cmat_eq_sum hH hE, ← Finset.add_sum_erase _ _ (show E ∈ H.filter (· ⊆ E) by simp [hE]),
    add_sub_cancel_left]
  refine Submodule.sum_mem _ fun F hF => ?_
  obtain ⟨hFE, hF'⟩ := Finset.mem_erase.1 hF
  have hF'' := Finset.mem_filter.1 hF'
  have hss : F ⊂ E := Finset.ssubset_iff_subset_ne.2 ⟨hF''.2, hFE⟩
  exact vmat_mem_span_pairSet hF''.1 (fun h => hu (h ▸ hss)) (fun h => hv (h ▸ hss))

private theorem cmat_mem_span_pairSet (hH : IsHierarchy univ H) {u v E : Finset X} (huv : u ≠ v)
    (hu : u ∈ H) (hv : v ∈ H) (hE : E ∈ H) (h : u ⊆ E ↔ v ⊆ E) :
    cmat E ∈ Submodule.span ℝ (pairSet H u v) := by
  rw [cmat_eq_sum hH hE]
  by_cases huE : u ⊆ E
  · have hvE := h.1 huE
    have hu' : u ∈ H.filter (· ⊆ E) := Finset.mem_filter.2 ⟨hu, huE⟩
    have hv' : v ∈ (H.filter (· ⊆ E)).erase u :=
      Finset.mem_erase.2 ⟨huv.symm, Finset.mem_filter.2 ⟨hv, hvE⟩⟩
    rw [← Finset.add_sum_erase _ _ hu', ← Finset.add_sum_erase _ _ hv', ← add_assoc]
    refine add_mem (pair_mem_span u v) (Submodule.sum_mem _ fun F hF => ?_)
    obtain ⟨hFv, hF'⟩ := Finset.mem_erase.1 hF
    obtain ⟨hFu, hF''⟩ := Finset.mem_erase.1 hF'
    exact vmat_mem_span_pairSet (Finset.mem_filter.1 hF'').1 hFu hFv
  · have hvE : ¬ v ⊆ E := fun hv => huE (h.2 hv)
    refine Submodule.sum_mem _ fun F hF => ?_
    have hF' := Finset.mem_filter.1 hF
    exact vmat_mem_span_pairSet hF'.1 (fun h => huE (h ▸ hF'.2)) (fun h => hvE (h ▸ hF'.2))

private theorem vmat_mul_vmat_mem_span_pairSet (hH : IsHierarchy univ H) {u v C D : Finset X}
    (hC : C ∈ H) (hD : D ∈ H) (hne : C ≠ D) (hCu : C ≠ u) (hCv : C ≠ v) (hDu : D ≠ u)
    (hDv : D ≠ v) : vmat H C * vmat H D ∈ Submodule.span ℝ (pairSet H u v) := by
  rcases hH.2.2.2 C hC D hD with h | h | h
  · obtain ⟨E, hE, hCE⟩ := exists_child hC (Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩)
    rw [vmat_comm hH hC hD, vmat_mul_vmat_of_child hH hD hC hE hCE]
    exact Submodule.smul_mem _ _ (vmat_mem_span_pairSet hC hCu hCv)
  · obtain ⟨E, hE, hDE⟩ := exists_child hD (Finset.ssubset_iff_subset_ne.2 ⟨h, hne.symm⟩)
    rw [vmat_mul_vmat_of_child hH hC hD hE hDE]
    exact Submodule.smul_mem _ _ (vmat_mem_span_pairSet hD hDu hDv)
  · rw [vmat_mul_vmat_of_disjoint hH hC hD h]
    exact zero_mem _

-- The span of `pairSet` is closed under products once the products involving the pair are.
private theorem closed_of (hH : IsHierarchy univ H) {u v : Finset X} (hu : u ∈ H) (hv : v ∈ H)
    (hsq : ∀ C ∈ H, C ≠ u → C ≠ v → ∑ E ∈ children H C, ((C.card : ℝ) - E.card) • cmat E ∈
      Submodule.span ℝ (pairSet H u v))
    (hpair : ∀ C ∈ H, C ≠ u → C ≠ v →
      vmat H C * (vmat H u + vmat H v) ∈ Submodule.span ℝ (pairSet H u v))
    (hMM : (vmat H u + vmat H v) * (vmat H u + vmat H v) ∈ Submodule.span ℝ (pairSet H u v))
    {A B : Matrix X X ℝ} (hA : A ∈ Submodule.span ℝ (pairSet H u v))
    (hB : B ∈ Submodule.span ℝ (pairSet H u v)) :
    A * B ∈ Submodule.span ℝ (pairSet H u v) := by
  have hmem : ∀ C ∈ ((internalNodes H).erase u).erase v, C ∈ H ∧ C ≠ u ∧ C ≠ v := fun C hC => by
    simp only [Finset.mem_erase, mem_internal] at hC
    exact ⟨hC.2.2.1, hC.2.1, hC.1⟩
  have hcomm : ∀ C ∈ H, (vmat H u + vmat H v) * vmat H C = vmat H C * (vmat H u + vmat H v) :=
    fun C hC => by rw [add_mul, mul_add, vmat_comm hH hu hC, vmat_comm hH hv hC]
  refine mul_mem_span_of (fun A hA B hB => ?_) hA hB
  rcases hA with rfl | ⟨C, hC, rfl⟩ <;> rcases hB with rfl | ⟨D, hD, rfl⟩
  · exact hMM
  · obtain ⟨hD, hDu, hDv⟩ := hmem D hD
    rw [hcomm D hD]
    exact hpair D hD hDu hDv
  · obtain ⟨hC, hCu, hCv⟩ := hmem C hC
    exact hpair C hC hCu hCv
  · obtain ⟨hC, hCu, hCv⟩ := hmem C hC
    obtain ⟨hD, hDu, hDv⟩ := hmem D hD
    by_cases hCD : C = D
    · subst hCD
      rw [vmat_mul_self hH hC]
      exact add_mem (Submodule.smul_mem _ _ (vmat_mem_span_pairSet hC hCu hCv))
        (hsq C hC hCu hCv)
    · exact vmat_mul_vmat_mem_span_pairSet hH hC hD hCD hCu hCv hDu hDv

-- Closure when `v` is a child of `u`.
private theorem closed_of_mem_children (hH : IsHierarchy univ H) {u v : Finset X} (hu : u ∈ H)
    (hv : v ∈ H) (hvu : v ∈ children H u) {A B : Matrix X X ℝ}
    (hA : A ∈ Submodule.span ℝ (pairSet H u v)) (hB : B ∈ Submodule.span ℝ (pairSet H u v)) :
    A * B ∈ Submodule.span ℝ (pairSet H u v) := by
  have hvu' := mem_children.1 hvu
  have huv : u ≠ v := fun h => hvu'.2.1.ne h.symm
  obtain ⟨x₀, hx₀⟩ := (hH.2.1 v hv).1
  -- Each child `E` of a cluster other than `u` and `v` contains both or neither.
  have hiff : ∀ C ∈ H, C ≠ u → ∀ E ∈ children H C, (u ⊆ E ↔ v ⊆ E) := by
    intro C hC hCu E hE
    refine ⟨fun h => hvu'.2.1.subset.trans h, fun h => ?_⟩
    rcases nested_of_mem hH (mem_of_mem_children hE) hu (h hx₀) (hvu'.2.1.subset hx₀)
      with hEu | huE
    · by_cases hEu' : E = u
      · rw [hEu']
      · by_cases hEv : E = v
        · exact absurd (parent_unique hH hvu hu (hEv ▸ hE) hC) (Ne.symm hCu)
        · exact absurd (Finset.ssubset_iff_subset_ne.2 ⟨hEu, hEu'⟩)
            (hvu'.2.2 E (mem_of_mem_children hE) (Finset.ssubset_iff_subset_ne.2 ⟨h, Ne.symm hEv⟩))
    · exact huE
  refine closed_of hH hu hv (fun C hC hCu hCv => Submodule.sum_mem _ fun E hE =>
    Submodule.smul_mem _ _ (cmat_mem_span_pairSet hH huv hu hv (mem_of_mem_children hE)
      (hiff C hC hCu E hE))) (fun C hC hCu hCv => ?_) ?_ hA hB
  · rw [mul_add]
    rcases hH.2.2.2 C hC u hu with h | h | h
    · obtain ⟨E, hE, hCE⟩ := exists_child hC (Finset.ssubset_iff_subset_ne.2 ⟨h, hCu⟩)
      rw [vmat_comm hH hC hu, vmat_mul_vmat_of_child hH hu hC hE hCE]
      by_cases hEv : E = v
      · subst hEv
        obtain ⟨F, hF, hCF⟩ := exists_child hC (Finset.ssubset_iff_subset_ne.2 ⟨hCE, hCv⟩)
        rw [vmat_comm hH hC hv, vmat_mul_vmat_of_child hH hv hC hF hCF, ← add_smul]
        exact Submodule.smul_mem _ _ (vmat_mem_span_pairSet hC hCu hCv)
      · rw [vmat_mul_vmat_of_disjoint hH hC hv (Finset.disjoint_of_subset_left hCE
          (disjoint_of_mem_children hH hE hvu hEv)), add_zero]
        exact Submodule.smul_mem _ _ (vmat_mem_span_pairSet hC hCu hCv)
    · obtain ⟨E, hE, huE⟩ := exists_child hu (Finset.ssubset_iff_subset_ne.2 ⟨h, Ne.symm hCu⟩)
      rw [vmat_mul_vmat_of_child hH hC hu hE huE,
        vmat_mul_vmat_of_child hH hC hv hE (hvu'.2.1.subset.trans huE), ← smul_add]
      exact Submodule.smul_mem _ _ (pair_mem_span u v)
    · rw [vmat_mul_vmat_of_disjoint hH hC hu h, vmat_mul_vmat_of_disjoint hH hC hv
        (Finset.disjoint_of_subset_right hvu'.2.1.subset h), add_zero]
      exact zero_mem _
  · have h1 : vmat H u * vmat H v = ((v.card : ℝ) - u.card) • vmat H v :=
      vmat_mul_vmat_of_child hH hu hv hvu (subset_refl v)
    have h2 : vmat H v * vmat H u = ((v.card : ℝ) - u.card) • vmat H v := by
      rw [← vmat_comm hH hu hv, h1]
    have h3 : vmat H u * vmat H u = -(u.card : ℝ) • vmat H u + (((u.card : ℝ) - v.card) • cmat v +
        ∑ E ∈ (children H u).erase v, ((u.card : ℝ) - E.card) • cmat E) := by
      rw [vmat_mul_self hH hu, ← Finset.add_sum_erase _ _ hvu]
    have h4 := vmat_mul_self hH hv
    have hM : (vmat H u + vmat H v) * (vmat H u + vmat H v) =
        -(u.card : ℝ) • (vmat H u + vmat H v) + (((u.card : ℝ) - v.card) • (cmat v - vmat H v) +
          ∑ E ∈ (children H u).erase v, ((u.card : ℝ) - E.card) • cmat E +
          ∑ F ∈ children H v, ((v.card : ℝ) - F.card) • cmat F) := by
      rw [add_mul, mul_add, mul_add, h1, h2, h3, h4]
      module
    rw [hM]
    refine add_mem (Submodule.smul_mem _ _ (pair_mem_span u v)) (add_mem (add_mem
      (Submodule.smul_mem _ _ (cmat_sub_vmat_mem_span_pairSet hH hv
        (fun h => (hvu'.2.1.trans h).ne rfl |>.elim) (fun h => h.ne rfl)))
      (Submodule.sum_mem _ fun E hE => Submodule.smul_mem _ _ ?_))
      (Submodule.sum_mem _ fun F hF => Submodule.smul_mem _ _ ?_))
    · obtain ⟨hEv, hE⟩ := Finset.mem_erase.1 hE
      have hdis := disjoint_of_mem_children hH hE hvu hEv
      refine cmat_mem_span_pairSet hH huv hu hv (mem_of_mem_children hE) ⟨fun h => ?_, fun h => ?_⟩
      · exact absurd ((mem_children.1 hE).2.1)
          (fun h' => h'.ne (Finset.Subset.antisymm h'.subset h))
      · exact absurd (Finset.disjoint_left.1 hdis (h hx₀)) (not_not.2 hx₀)
    · have hFv := (mem_children.1 hF).2.1
      refine cmat_mem_span_pairSet hH huv hu hv (mem_of_mem_children hF) ⟨fun h => ?_, fun h => ?_⟩
      · exact absurd (hFv.trans hvu'.2.1) (fun h' => h'.ne (Finset.Subset.antisymm h'.subset h))
      · exact absurd hFv (fun h' => h'.ne (Finset.Subset.antisymm h'.subset h))

-- Closure when `u` and `v` are children of `p` with the same number of states.
private theorem closed_of_siblings (hH : IsHierarchy univ H) {u v p : Finset X} (hu : u ∈ H)
    (hv : v ∈ H) (hp : p ∈ H) (hup : u ∈ children H p) (hvp : v ∈ children H p) (huv : u ≠ v)
    (hcard : u.card = v.card) {A B : Matrix X X ℝ} (hA : A ∈ Submodule.span ℝ (pairSet H u v))
    (hB : B ∈ Submodule.span ℝ (pairSet H u v)) :
    A * B ∈ Submodule.span ℝ (pairSet H u v) := by
  have hdis : Disjoint u v := disjoint_of_mem_children hH hup hvp huv
  obtain ⟨xu, hxu⟩ := (hH.2.1 u hu).1
  obtain ⟨xv, hxv⟩ := (hH.2.1 v hv).1
  have hup' := mem_children.1 hup
  have hvp' := mem_children.1 hvp
  have hnvu : ¬ v ⊆ u := fun h => Finset.disjoint_left.1 hdis (h hxv) hxv
  have hnuv : ¬ u ⊆ v := fun h => Finset.disjoint_left.1 hdis hxu (h hxu)
  have hcardR : (v.card : ℝ) = u.card := by exact_mod_cast hcard.symm
  -- Each child of a cluster other than `p` contains both `u` and `v` or neither.
  have hiff : ∀ C ∈ H, C ≠ p → ∀ E ∈ children H C, (u ⊆ E ↔ v ⊆ E) := by
    intro C hC hCp E hE
    have hEH := mem_of_mem_children hE
    constructor
    · intro h
      by_cases hEu : E = u
      · exact absurd (parent_unique hH hup hp (hEu ▸ hE) hC) (Ne.symm hCp)
      · exact hvp'.2.1.subset.trans (subset_of_mem_children_of_ssubset hH hup hp hEH
          (Finset.ssubset_iff_subset_ne.2 ⟨h, Ne.symm hEu⟩))
    · intro h
      by_cases hEv : E = v
      · exact absurd (parent_unique hH hvp hp (hEv ▸ hE) hC) (Ne.symm hCp)
      · exact hup'.2.1.subset.trans (subset_of_mem_children_of_ssubset hH hvp hp hEH
          (Finset.ssubset_iff_subset_ne.2 ⟨h, Ne.symm hEv⟩))
  -- The children of `u` and of `v` contain neither `u` nor `v`.
  have hbelow : ∀ w ∈ ({u, v} : Finset (Finset X)), ∀ E ∈ children H w,
      cmat E ∈ Submodule.span ℝ (pairSet H u v) := by
    intro w hw E hE
    have hEw := (mem_children.1 hE).2.1
    have hw' : w = u ∨ w = v := by simpa using hw
    refine cmat_mem_span_pairSet hH huv hu hv (mem_of_mem_children hE) ⟨fun h => ?_, fun h => ?_⟩
    · rcases hw' with rfl | rfl
      · exact absurd (Finset.Subset.antisymm hEw.subset h) hEw.ne
      · exact absurd (h.trans hEw.subset) hnuv
    · rcases hw' with rfl | rfl
      · exact absurd (h.trans hEw.subset) hnvu
      · exact absurd (Finset.Subset.antisymm hEw.subset h) hEw.ne
  refine closed_of hH hu hv (fun C hC hCu hCv => ?_) (fun C hC hCu hCv => ?_) ?_ hA hB
  · by_cases hCp : C = p
    · rw [hCp, ← Finset.add_sum_erase _ _ hup, ← Finset.add_sum_erase _ _
        (show v ∈ (children H p).erase u from Finset.mem_erase.2 ⟨huv.symm, hvp⟩), hcardR]
      have hsplit : ((p.card : ℝ) - u.card) • cmat u + (((p.card : ℝ) - u.card) • cmat v +
          ∑ E ∈ ((children H p).erase u).erase v, ((p.card : ℝ) - E.card) • cmat E) =
          ((p.card : ℝ) - u.card) • ((vmat H u + vmat H v) + (cmat u - vmat H u) +
            (cmat v - vmat H v)) +
          ∑ E ∈ ((children H p).erase u).erase v, ((p.card : ℝ) - E.card) • cmat E := by
        module
      rw [hsplit]
      refine add_mem (Submodule.smul_mem _ _ (add_mem (add_mem (pair_mem_span u v)
        (cmat_sub_vmat_mem_span_pairSet hH hu (fun h => h.ne rfl) (fun h => hnvu h.subset)))
        (cmat_sub_vmat_mem_span_pairSet hH hv (fun h => hnuv h.subset) (fun h => h.ne rfl))))
        (Submodule.sum_mem _ fun E hE => Submodule.smul_mem _ _ ?_)
      obtain ⟨hEv, hE'⟩ := Finset.mem_erase.1 hE
      obtain ⟨hEu, hE⟩ := Finset.mem_erase.1 hE'
      have hdu := disjoint_of_mem_children hH hE hup hEu
      have hdv := disjoint_of_mem_children hH hE hvp hEv
      refine cmat_mem_span_pairSet hH huv hu hv (mem_of_mem_children hE) ⟨fun h => ?_, fun h => ?_⟩
      · exact absurd (Finset.disjoint_left.1 hdu (h hxu)) (not_not.2 hxu)
      · exact absurd (Finset.disjoint_left.1 hdv (h hxv)) (not_not.2 hxv)
    · exact Submodule.sum_mem _ fun E hE => Submodule.smul_mem _ _
        (cmat_mem_span_pairSet hH huv hu hv (mem_of_mem_children hE) (hiff C hC hCp E hE))
  · rw [mul_add]
    rcases hH.2.2.2 C hC u hu with h | h | h
    · obtain ⟨E, hE, hCE⟩ := exists_child hC (Finset.ssubset_iff_subset_ne.2 ⟨h, hCu⟩)
      rw [vmat_comm hH hC hu, vmat_mul_vmat_of_child hH hu hC hE hCE,
        vmat_mul_vmat_of_disjoint hH hC hv (Finset.disjoint_of_subset_left h hdis), add_zero]
      exact Submodule.smul_mem _ _ (vmat_mem_span_pairSet hC hCu hCv)
    · have hpC := subset_of_mem_children_of_ssubset hH hup hp hC
        (Finset.ssubset_iff_subset_ne.2 ⟨h, Ne.symm hCu⟩)
      by_cases hCp : C = p
      · rw [hCp, vmat_mul_vmat_of_child hH hp hu hup (subset_refl u),
          vmat_mul_vmat_of_child hH hp hv hvp (subset_refl v), hcardR, ← smul_add]
        exact Submodule.smul_mem _ _ (pair_mem_span u v)
      · obtain ⟨E, hE, hpE⟩ := exists_child hp (Finset.ssubset_iff_subset_ne.2 ⟨hpC, Ne.symm hCp⟩)
        rw [vmat_mul_vmat_of_child hH hC hu hE (hup'.2.1.subset.trans hpE),
          vmat_mul_vmat_of_child hH hC hv hE (hvp'.2.1.subset.trans hpE), ← smul_add]
        exact Submodule.smul_mem _ _ (pair_mem_span u v)
    · rw [vmat_mul_vmat_of_disjoint hH hC hu h, zero_add]
      rcases hH.2.2.2 C hC v hv with h' | h' | h'
      · obtain ⟨E, hE, hCE⟩ := exists_child hC (Finset.ssubset_iff_subset_ne.2 ⟨h', hCv⟩)
        rw [vmat_comm hH hC hv, vmat_mul_vmat_of_child hH hv hC hE hCE]
        exact Submodule.smul_mem _ _ (vmat_mem_span_pairSet hC hCu hCv)
      · have hpC := subset_of_mem_children_of_ssubset hH hvp hp hC
          (Finset.ssubset_iff_subset_ne.2 ⟨h', Ne.symm hCv⟩)
        exact absurd (Finset.disjoint_left.1 h (hpC (hup'.2.1.subset hxu))) (not_not.2 hxu)
      · rw [vmat_mul_vmat_of_disjoint hH hC hv h']
        exact zero_mem _
  · have h0 : vmat H u * vmat H v = 0 := vmat_mul_vmat_of_disjoint hH hu hv hdis
    have h0' : vmat H v * vmat H u = 0 := vmat_mul_vmat_of_disjoint hH hv hu hdis.symm
    have hM : (vmat H u + vmat H v) * (vmat H u + vmat H v) =
        -(u.card : ℝ) • (vmat H u + vmat H v) +
          ((∑ E ∈ children H u, ((u.card : ℝ) - E.card) • cmat E) +
            ∑ F ∈ children H v, ((v.card : ℝ) - F.card) • cmat F) := by
      rw [add_mul, mul_add, mul_add, h0, h0', vmat_mul_self hH hu, vmat_mul_self hH hv, hcardR]
      module
    rw [hM]
    exact add_mem (Submodule.smul_mem _ _ (pair_mem_span u v)) (add_mem
      (Submodule.sum_mem _ fun E hE => Submodule.smul_mem _ _ (hbelow u (by simp) E hE))
      (Submodule.sum_mem _ fun F hF => Submodule.smul_mem _ _ (hbelow v (by simp) F hF)))

-- Every matrix of the span has the same entry at a pair with mrca `u` and at one with mrca `v`.
private theorem entry_eq_of_mem_span_pairSet {u v : Finset X} (huv : u ≠ v) {xu yu xv yv : X}
    (hxu : xu ≠ yu) (hxv : xv ≠ yv) (hmu : mrca H xu yu = u) (hmv : mrca H xv yv = v)
    {A : Matrix X X ℝ} (hA : A ∈ Submodule.span ℝ (pairSet H u v)) : A xu yu = A xv yv := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨C, hC, rfl⟩
    · simp [Matrix.add_apply, vmat_apply_of_ne hxu, vmat_apply_of_ne hxv, hmu, hmv, huv,
        huv.symm]
    · simp only [Finset.mem_coe, Finset.mem_erase] at hC
      simp [vmat_apply_of_ne hxu, vmat_apply_of_ne hxv, hmu, hmv, Ne.symm hC.1, Ne.symm hC.2.1]
  | zero => rfl
  | add x y _ _ hx hy => simp [Matrix.add_apply, hx, hy]
  | smul c x _ hx => simp [Matrix.smul_apply, hx]

private theorem not_closed_of_entry {u v : Finset X} (huv : u ≠ v) {xu yu xv yv : X}
    (hxu : xu ≠ yu) (hxv : xv ≠ yv) (hmu : mrca H xu yu = u) (hmv : mrca H xv yv = v)
    {g : Matrix X X ℝ} (hg : g ∈ Submodule.span ℝ (pairSet H u v))
    (hne : (g * (vmat H u + vmat H v)) xu yu ≠ (g * (vmat H u + vmat H v)) xv yv) :
    ¬ ∀ A ∈ Submodule.span ℝ (pairSet H u v), ∀ B ∈ Submodule.span ℝ (pairSet H u v),
      A * B ∈ Submodule.span ℝ (pairSet H u v) :=
  fun h => hne (entry_eq_of_mem_span_pairSet huv hxu hxv hmu hmv (h g hg _ (pair_mem_span u v)))

-- Not closed when `v` is strictly below `u` but not a child of `u`.
private theorem not_closed_of_ssubset (hH : IsHierarchy univ H) {u v : Finset X}
    (hu : u ∈ internalNodes H) (hv : v ∈ internalNodes H) (hvu : v ⊂ u) (hnc : v ∉ children H u) :
    ¬ ∀ A ∈ Submodule.span ℝ (pairSet H u v), ∀ B ∈ Submodule.span ℝ (pairSet H u v),
      A * B ∈ Submodule.span ℝ (pairSet H u v) := by
  have hu' := mem_internal.1 hu
  have hv' := mem_internal.1 hv
  have huv : u ≠ v := fun h => hvu.ne h.symm
  obtain ⟨xu, yu, hxu, hmu⟩ := exists_mrca_eq hH hu
  obtain ⟨xv, yv, hxv, hmv⟩ := exists_mrca_eq hH hv
  obtain ⟨E, hE, hvE⟩ := exists_child hv'.1 hvu
  have hEv : E ≠ v := fun h => hnc (h ▸ hE)
  have hvE' : v ⊂ E := Finset.ssubset_iff_subset_ne.2 ⟨hvE, Ne.symm hEv⟩
  have hEu : E ≠ u := (mem_children.1 hE).2.1.ne
  have hEH := mem_of_mem_children hE
  obtain ⟨E', hE', hvE''⟩ := exists_child hv'.1 hvE'
  have hlt : (E'.card : ℝ) < E.card := by
    exact_mod_cast Finset.card_lt_card (mem_children.1 hE').2.1
  refine not_closed_of_entry huv hxu hxv hmu hmv (vmat_mem_span_pairSet hEH hEu hEv) ?_
  rw [mul_add, vmat_comm hH hEH hu'.1, vmat_mul_vmat_of_child hH hu'.1 hEH hE (subset_refl E),
    vmat_mul_vmat_of_child hH hEH hv'.1 hE' hvE'']
  simp only [Matrix.add_apply, Matrix.smul_apply, vmat_apply_of_ne hxu, vmat_apply_of_ne hxv, hmu,
    hmv, smul_eq_mul]
  simp [Ne.symm hEu, huv, Ne.symm hEv]
  linarith

-- Not closed when `u` and `v` are children of `p` with different numbers of states.
private theorem not_closed_of_siblings (hH : IsHierarchy univ H) {u v p : Finset X}
    (hu : u ∈ internalNodes H) (hv : v ∈ internalNodes H) (hp : p ∈ H) (hup : u ∈ children H p)
    (hvp : v ∈ children H p) (huv : u ≠ v) (hcard : u.card ≠ v.card) :
    ¬ ∀ A ∈ Submodule.span ℝ (pairSet H u v), ∀ B ∈ Submodule.span ℝ (pairSet H u v),
      A * B ∈ Submodule.span ℝ (pairSet H u v) := by
  have hu' := mem_internal.1 hu
  have hv' := mem_internal.1 hv
  obtain ⟨xu, yu, hxu, hmu⟩ := exists_mrca_eq hH hu
  obtain ⟨xv, yv, hxv, hmv⟩ := exists_mrca_eq hH hv
  have hpu : p ≠ u := fun h => (mem_children.1 hup).2.1.ne h.symm
  have hpv : p ≠ v := fun h => (mem_children.1 hvp).2.1.ne h.symm
  refine not_closed_of_entry huv hxu hxv hmu hmv (vmat_mem_span_pairSet hp hpu hpv) ?_
  rw [mul_add, vmat_mul_vmat_of_child hH hp hu'.1 hup (subset_refl u),
    vmat_mul_vmat_of_child hH hp hv'.1 hvp (subset_refl v)]
  simp only [Matrix.add_apply, Matrix.smul_apply, vmat_apply_of_ne hxu, vmat_apply_of_ne hxv, hmu,
    hmv, smul_eq_mul]
  simp only [huv, huv.symm, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
  intro h
  exact hcard (by exact_mod_cast (by linarith : (u.card : ℝ) = v.card))

-- Not closed when `u` and `v` are disjoint and the parent `p` of `u` does not contain `v`.
private theorem not_closed_of_disjoint (hH : IsHierarchy univ H) {u v p : Finset X}
    (hu : u ∈ internalNodes H) (hv : v ∈ internalNodes H) (hp : p ∈ H) (hup : u ∈ children H p)
    (hdis : Disjoint u v) (hvp : ¬ v ⊆ p) :
    ¬ ∀ A ∈ Submodule.span ℝ (pairSet H u v), ∀ B ∈ Submodule.span ℝ (pairSet H u v),
      A * B ∈ Submodule.span ℝ (pairSet H u v) := by
  have hu' := mem_internal.1 hu
  have hv' := mem_internal.1 hv
  obtain ⟨xu, yu, hxu, hmu⟩ := exists_mrca_eq hH hu
  obtain ⟨xv, yv, hxv, hmv⟩ := exists_mrca_eq hH hv
  have hup' := (mem_children.1 hup).2.1
  have huv : u ≠ v := fun h => Finset.disjoint_left.1 hdis (left_mem_mrca xu yu |>
    fun hx => hmu ▸ hx) (h ▸ hmu ▸ left_mem_mrca xu yu)
  have hpv : Disjoint p v := by
    rcases hH.2.2.2 p hp v hv'.1 with h | h | h
    · have hx : xu ∈ u := hmu ▸ left_mem_mrca xu yu
      exact absurd (h (hup'.subset hx)) (Finset.disjoint_left.1 hdis hx)
    · exact absurd h hvp
    · exact h
  have hpu : p ≠ u := fun h => hup'.ne h.symm
  have hpv' : p ≠ v := fun h => hvp (h ▸ subset_refl p)
  have hlt : (u.card : ℝ) < p.card := by exact_mod_cast Finset.card_lt_card hup'
  refine not_closed_of_entry huv hxu hxv hmu hmv (vmat_mem_span_pairSet hp hpu hpv') ?_
  rw [mul_add, vmat_mul_vmat_of_child hH hp hu'.1 hup (subset_refl u),
    vmat_mul_vmat_of_disjoint hH hp hv'.1 hpv, add_zero]
  simp only [Matrix.smul_apply, vmat_apply_of_ne hxu, vmat_apply_of_ne hxv, hmu, hmv, smul_eq_mul]
  simp only [huv.symm, ite_true, ite_false, mul_one, mul_zero]
  linarith

private theorem cond_of_closed (hH : IsHierarchy univ H) {u v : Finset X} (hu : u ∈ internalNodes H)
    (hv : v ∈ internalNodes H) (huv : u ≠ v)
    (h : ∀ A ∈ Submodule.span ℝ (pairSet H u v), ∀ B ∈ Submodule.span ℝ (pairSet H u v),
      A * B ∈ Submodule.span ℝ (pairSet H u v)) :
    v ∈ children H u ∨ u ∈ children H v ∨
      ∃ p ∈ H, u ∈ children H p ∧ v ∈ children H p ∧ u.card = v.card := by
  by_contra hno
  simp only [not_or, not_exists, not_and] at hno
  obtain ⟨h1, h2, h3⟩ := hno
  have hu' := mem_internal.1 hu
  have hv' := mem_internal.1 hv
  obtain ⟨xu, hxu⟩ := (hH.2.1 u hu'.1).1
  obtain ⟨xv, hxv⟩ := (hH.2.1 v hv'.1).1
  rcases hH.2.2.2 u hu'.1 v hv'.1 with huv' | hvu' | hdis
  · rw [pairSet_comm] at h
    exact not_closed_of_ssubset hH hv hu (Finset.ssubset_iff_subset_ne.2 ⟨huv', huv⟩) h2 h
  · exact not_closed_of_ssubset hH hu hv (Finset.ssubset_iff_subset_ne.2 ⟨hvu', Ne.symm huv⟩) h1 h
  · have hune : u ≠ univ := fun h => Finset.disjoint_left.1 hdis (h ▸ mem_univ xv) hxv
    have hvne : v ≠ univ := fun h => Finset.disjoint_left.1 hdis hxu (h ▸ mem_univ xu)
    obtain ⟨pu, hpuH, hpu⟩ := exists_parent hH hu'.1 hune
    obtain ⟨pv, hpvH, hpv⟩ := exists_parent hH hv'.1 hvne
    by_cases hsib : v ⊆ pu ∧ u ⊆ pv
    · have hv_pu : v ⊂ pu := Finset.ssubset_iff_subset_ne.2 ⟨hsib.1, fun h =>
        Finset.disjoint_left.1 hdis hxu (h ▸ (mem_children.1 hpu).2.1.subset hxu)⟩
      have hu_pv : u ⊂ pv := Finset.ssubset_iff_subset_ne.2 ⟨hsib.2, fun h =>
        Finset.disjoint_left.1 hdis (h ▸ (mem_children.1 hpv).2.1.subset hxv) hxv⟩
      have heq : pu = pv := Finset.Subset.antisymm
        (subset_of_mem_children_of_ssubset hH hpu hpuH hpvH hu_pv)
        (subset_of_mem_children_of_ssubset hH hpv hpvH hpuH hv_pu)
      rw [← heq] at hpv
      exact not_closed_of_siblings hH hu hv hpuH hpu hpv huv (h3 pu hpuH hpu hpv) h
    · rcases not_and_or.1 hsib with hvpu | hupv
      · exact not_closed_of_disjoint hH hu hv hpuH hpu hdis hvpu h
      · rw [pairSet_comm] at h
        exact not_closed_of_disjoint hH hv hu hpvH hpv hdis.symm hupv h

private theorem phylosymmetricAlgebra_update_eq (hH : IsHierarchy univ H) {ω : Finset X → ℝ}
    (hω : Set.InjOn ω ↑(internalNodes H)) {u v : Finset X} (hu : u ∈ internalNodes H)
    (hv : v ∈ internalNodes H) (huv : u ≠ v) :
    phylosymmetricAlgebra H (Function.update ω v (ω u)) = Submodule.span ℝ (pairSet H u v) := by
  rw [phylosymmetricAlgebra]
  congr 1
  set ω' := Function.update ω v (ω u) with hω'
  have hω'v : ω' v = ω u := Function.update_self _ _ _
  have hω'C : ∀ C, C ≠ v → ω' C = ω C := fun C hC => Function.update_of_ne hC _ _
  have hpair : rateMatrix H ω' (ω u) = vmat H u + vmat H v := by
    rw [rateMatrix_eq_sum hH]
    have : (internalNodes H).filter (fun C => ω' C = ω u) = {u, v} := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hC, hCα⟩
        by_cases hCv : C = v
        · exact Or.inr hCv
        · rw [hω'C C hCv] at hCα
          exact Or.inl (hω hC hu hCα)
      · rintro (rfl | rfl)
        · exact ⟨hu, hω'C _ huv⟩
        · exact ⟨hv, hω'v⟩
    rw [this, Finset.sum_pair huv]
  have hsingle : ∀ C ∈ internalNodes H, C ≠ u → C ≠ v → rateMatrix H ω' (ω C) = vmat H C := by
    intro C hC hCu hCv
    rw [rateMatrix_eq_sum hH]
    have : (internalNodes H).filter (fun D => ω' D = ω C) = {C} := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hD, hDα⟩
        by_cases hDv : D = v
        · rw [hDv, hω'v] at hDα
          exact absurd (hω hu hC hDα) (Ne.symm hCu)
        · rw [hω'C D hDv] at hDα
          exact hω hD hC hDα
      · rintro rfl
        exact ⟨hC, hω'C _ hCv⟩
    rw [this, Finset.sum_singleton]
  ext A
  simp only [Set.mem_image, Finset.mem_coe, rates, Finset.mem_image, pairSet, Set.mem_insert_iff]
  constructor
  · rintro ⟨α, ⟨C, hC, rfl⟩, rfl⟩
    by_cases hCv : C = v
    · left
      rw [hCv, hω'v, hpair]
    · by_cases hCu : C = u
      · left
        rw [hCu, hω'C _ huv, hpair]
      · right
        exact ⟨C, by simp [Finset.mem_erase, hCu, hCv, hC], by
          rw [hω'C _ hCv, hsingle C hC hCu hCv]⟩
  · rintro (rfl | ⟨C, hC, rfl⟩)
    · exact ⟨ω u, ⟨u, hu, hω'C _ huv⟩, hpair⟩
    · simp only [Finset.mem_erase] at hC
      exact ⟨ω C, ⟨C, hC.2.2, hω'C _ hC.1⟩, hsingle C hC.2.2 hC.2.1 hC.1⟩

/-- **Phylosymmetric algebra: equal rates at two vertices.** Let $H$ be the hierarchy of a rooted
tree whose leaves are the states $X$, with a different rate at each non-leaf vertex, and let
$u \ne v$ be non-leaf vertices. Giving $v$ the rate of $u$, so that $u$ and $v$ share one rate and
the other rates stay distinct, keeps the phylosymmetric algebra closed under matrix multiplication
if and only if $u$ is the parent of $v$, or $v$ is the parent of $u$, or $u$ and $v$ are siblings
(children of one vertex) with the same number of leaves below them.

Source's version: stated there for interior vertices; here $u$ and $v$ may be any two non-leaf
vertices, the root included.

Source: M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new
tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151,
https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version
read), Section 5, Definition 10 and Theorems 9, 10 and 11. -/
theorem mul_mem_phylosymmetricAlgebra_update_iff (hH : IsHierarchy univ H) {ω : Finset X → ℝ}
    (hω : Set.InjOn ω ↑(internalNodes H)) {u v : Finset X} (hu : u ∈ internalNodes H)
    (hv : v ∈ internalNodes H) (huv : u ≠ v) :
    (∀ A ∈ phylosymmetricAlgebra H (Function.update ω v (ω u)),
      ∀ B ∈ phylosymmetricAlgebra H (Function.update ω v (ω u)),
        A * B ∈ phylosymmetricAlgebra H (Function.update ω v (ω u))) ↔
      v ∈ children H u ∨ u ∈ children H v ∨
        ∃ p ∈ H, u ∈ children H p ∧ v ∈ children H p ∧ u.card = v.card := by
  rw [phylosymmetricAlgebra_update_eq hH hω hu hv huv]
  have hu' := mem_internal.1 hu
  have hv' := mem_internal.1 hv
  refine ⟨cond_of_closed hH hu hv huv, ?_⟩
  rintro (h | h | ⟨p, hp, hup, hvp, hcard⟩)
  · exact fun A hA B hB => closed_of_mem_children hH hu'.1 hv'.1 h hA hB
  · rw [pairSet_comm]
    exact fun A hA B hB => closed_of_mem_children hH hv'.1 hu'.1 h hA hB
  · exact fun A hA B hB => closed_of_siblings hH hu'.1 hv'.1 hp hup hvp huv hcard hA hB

end EqualRates

end Domains.Biology.Phylogenetics.PhylosymmetricAlgebra
