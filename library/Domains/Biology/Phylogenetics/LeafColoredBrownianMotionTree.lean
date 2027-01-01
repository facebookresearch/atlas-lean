/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.Phylogenetics.PhylosymmetricAlgebra
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.SetNotation

/-!
# Vertex-regular derived graphs of leaf-colored Brownian motion tree models

A rooted phylogenetic tree with a root leaf and non-root leaves $S$ is determined by its clusters,
the sets of non-root leaves below each node: they form a hierarchy on $S$ (every two clusters are
nested or disjoint, and $S$ and the singletons are clusters). Its internal nodes are the clusters
with at least two leaves; the lowest common ancestor of two leaves is the smallest cluster
containing both, and the parent of a leaf $i$ is the smallest cluster strictly containing $\{i\}$.

Color the non-root leaves, and color the internal nodes with pairwise distinct colors. The
Brownian motion tree (BMT) model then gives a colored complete graph on $S$, the BMT-derived graph:
the vertex $i$ has the color of the leaf $i$ and the edge $\{i, k\}$ the color of the lowest
common ancestor of $i$ and $k$. It is vertex-regular when equal vertex colors force equal colors
on the corresponding edges. This file proves that the derived graph is vertex-regular exactly when
non-root leaves of the same color have the same parent. The toric description of the reciprocal
variety of a vertex-regular leaf-colored model is not formalized.

## Main results

* `vertexRegular_iff_eq_parent`: the derived graph is vertex-regular if and only if same-colored
  non-root leaves have the same parent.

## Conventions

The non-root leaves are a finite set `S` of a fintype `α`, and the clusters are a family
`H : Finset (Finset α)` with `Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy S H`. The lowest
common ancestor of `i` and `k` is `PhylosymmetricAlgebra.mrca H i k`, the intersection of the
clusters containing both, which for `i, k ∈ S` is the smallest such cluster. The parent of `i` is
written as the intersection `(H.filter fun C => i ∈ C ∧ C ≠ {i}).inf id` of the clusters strictly
containing `{i}`; it is the smallest such cluster when `S` has a leaf other than `i` (for a lone
leaf the family is empty and the intersection is the whole type). Leaf colors are `c : α → Cv`
and internal-node colors are `κ : Finset α → Ce`, injective on
`MultifurcatingHistories.internalNodes H`, the clusters with at least two elements.

## References

* [E. Cardwell, A. Maraj and A. Ribot, *Toric multivariate Gaussian models from symmetries in a
  tree* (Section 3.1 (Theorems 6–7, quoting prior BMT results), Theorem 4, Proposition 13,
  Theorem 17 and Theorem 1)][cardwell2026toric] (not read; unverified)
-/

public section

namespace Domains.Biology.Phylogenetics.LeafColoredBrownianMotionTree

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.PhylosymmetricAlgebra (mrca mem_mrca)
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (internalNodes
  mem_internalNodes)

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- In a hierarchy the clusters containing a common point form a chain, so the intersection of a
nonempty family of them is one of them. -/
private theorem inf_id_mem_of_hierarchy {S : Finset α} {H : Finset (Finset α)}
    (hH : IsHierarchy S H) (x : α) (F : Finset (Finset α)) (hF : F ⊆ H)
    (hx : ∀ C ∈ F, x ∈ C) (hne : F.Nonempty) : F.inf id ∈ F := by
  rw [← inf'_eq_inf hne]
  refine inf'_mem (F : Set (Finset α)) (fun C hC D hD => ?_) F hne id fun C hC => hC
  rcases hH.2.2.2 C (hF hC) D (hF hD) with h | h | h
  · rw [inf_eq_left.2 h]
    exact hC
  · rw [inf_eq_right.2 h]
    exact hD
  · exact absurd (hx D hD) (disjoint_left.1 h (hx C hC))

/-- **Vertex-regular derived graphs of leaf-colored Brownian motion tree models.** Let $T$ be a
rooted phylogenetic tree with a root leaf and non-root leaves $S$, described by its clusters (the
sets of non-root leaves below its nodes), so that every two clusters are nested or disjoint and $S$
and the singletons are clusters. The internal nodes are the clusters with at least two leaves; the
lowest common ancestor $\mathrm{lca}(i, k)$ of two non-root leaves is the smallest cluster
containing both, and the parent $\mathrm{pa}(i)$ of a non-root leaf $i$ is the smallest cluster
strictly containing $\{i\}$ (it exists when $S$ has another leaf, since $S$ is a cluster). Color
the non-root leaves by $c$ and the internal nodes by $\kappa$, with distinct internal nodes getting
distinct colors. The Brownian motion tree (BMT) derived graph is the complete graph on $S$ in
which the vertex $i$ has color $c(i)$ and the edge $\{i, k\}$ has color
$\kappa(\mathrm{lca}(i, k))$; it is vertex-regular when, for all distinct $i, j \in S$ with
$c(i) = c(j)$ and all $k \in S \setminus \{i, j\}$, the edges $\{i, k\}$ and $\{j, k\}$ have
the same color. Then the derived graph is vertex-regular if and only if any two distinct non-root
leaves of the same color have the same parent. The page states the parent condition for all
leaves, the root leaf included; it is proved here for the non-root leaves.

Source: Derived here from the repository page
[Toric reciprocal varieties of leaf-colored Brownian motion tree models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/phylogenetics/substitution-models/models-alignment-and-identifiability/brownian-motion-tree-models/toric-reciprocal-varieties-of-leaf-colored-brownian-motion-tree-models.md),
which credits [E. Cardwell, A. Maraj and A. Ribot, *Toric multivariate Gaussian models from
symmetries in a tree* (Section 3.1 (Theorems 6–7, quoting prior BMT results), Theorem 4,
Proposition 13, Theorem 17 and Theorem 1)][cardwell2026toric] (not read; unverified). -/
theorem vertexRegular_iff_eq_parent {S : Finset α} {H : Finset (Finset α)}
    (hH : IsHierarchy S H) {Cv Ce : Type*} (c : α → Cv) (κ : Finset α → Ce)
    (hκ : Set.InjOn κ ↑(internalNodes H)) :
    (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → c i = c j → k ≠ i → k ≠ j →
        κ (mrca H i k) = κ (mrca H j k)) ↔
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i = c j →
        (H.filter fun C => i ∈ C ∧ C ≠ {i}).inf id =
          (H.filter fun C => j ∈ C ∧ C ≠ {j}).inf id := by
  have hmrca : ∀ i k, mrca H i k = (H.filter fun C => i ∈ C ∧ k ∈ C).inf id := fun i k => by
    ext z
    simp [Finset.mem_inf, mem_mrca, and_imp]
  replace hκ : Set.InjOn κ {C | C ∈ H ∧ 1 < C.card} := by
    simpa [Set.InjOn, mem_internalNodes] using hκ
  simp only [hmrca]
  set lca : α → α → Finset α := fun i k => (H.filter fun C => i ∈ C ∧ k ∈ C).inf id
    with hlca
  set parent : α → Finset α := fun i => (H.filter fun C => i ∈ C ∧ C ≠ {i}).inf id with hparent
  change (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → c i = c j → k ≠ i → k ≠ j →
      κ (lca i k) = κ (lca j k)) ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i = c j → parent i = parent j
  have hlcaMem : ∀ i ∈ S, ∀ k ∈ S, lca i k ∈ H.filter fun C => i ∈ C ∧ k ∈ C :=
    fun i hi k hk => inf_id_mem_of_hierarchy hH i _ (filter_subset _ _)
      (fun C hC => (mem_filter.1 hC).2.1) ⟨S, mem_filter.2 ⟨hH.1, hi, hk⟩⟩
  have hparMem : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → parent i ∈ H.filter fun C => i ∈ C ∧ C ≠ {i} := by
    intro i hi j hj hij
    refine inf_id_mem_of_hierarchy hH i _ (filter_subset _ _)
      (fun C hC => (mem_filter.1 hC).2.1) ⟨S, mem_filter.2 ⟨hH.1, hi, fun h => hij ?_⟩⟩
    have : j ∈ ({i} : Finset α) := h ▸ hj
    exact (mem_singleton.1 this).symm
  have hpar_le : ∀ i, ∀ C ∈ H, i ∈ C → C ≠ {i} → parent i ⊆ C := fun i C hC hi hne =>
    inf_le (f := id) (mem_filter.2 ⟨hC, hi, hne⟩)
  have hlca_le : ∀ i k, ∀ C ∈ H, i ∈ C → k ∈ C → lca i k ⊆ C := fun i k C hC hi hk =>
    inf_le (f := id) (mem_filter.2 ⟨hC, hi, hk⟩)
  have hcard : ∀ C : Finset α, ∀ x y, x ∈ C → y ∈ C → x ≠ y → 1 < C.card :=
    fun C x y hx hy hxy => one_lt_card.2 ⟨x, hx, y, hy, hxy⟩
  have hlca_comm : ∀ i j, lca i j = lca j i := fun i j => by
    simp only [hlca]
    congr 1
    ext C
    simp [and_comm]
  constructor
  · intro hreg i hi j hj hij hc
    by_contra hne
    have hm := hlcaMem i hi j hj
    simp only [mem_filter] at hm
    have hmi : lca i j ≠ {i} := fun h => hij (by
      have : j ∈ ({i} : Finset α) := h ▸ hm.2.2
      exact (mem_singleton.1 this).symm)
    have hmj : lca i j ≠ {j} := fun h => hij (by
      have : i ∈ ({j} : Finset α) := h ▸ hm.2.1
      exact mem_singleton.1 this)
    -- if the parent of `i` lies strictly inside `lca i j`, a third leaf separates `i` from `j`
    have key : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i = c j → parent i ≠ lca i j →
        parent i ⊆ lca i j → False := by
      intro i hi j hj hij hc hne' hsub
      obtain ⟨hpH, hpi', hpne⟩ := by simpa only [mem_filter] using hparMem i hi j hj hij
      have hjp : j ∉ parent i := fun hj' =>
        hne' (Subset.antisymm hsub (hlca_le i j _ hpH hpi' hj'))
      obtain ⟨k, hk, hki⟩ := ((Finset.nontrivial_iff_ne_singleton hpi').2 hpne).exists_ne i
      have hkS : k ∈ S := (hH.2.1 _ hpH).2 hk
      have hkj : k ≠ j := fun h => hjp (h ▸ hk)
      have h1 := hreg i hi j hj k hkS hij hc hki hkj
      have hik := hlcaMem i hi k hkS
      have hjk := hlcaMem j hj k hkS
      simp only [mem_filter] at hik hjk
      have hlt : lca i k ⊆ parent i := hlca_le i k _ hpH hpi' hk
      have hdiff : lca i k ≠ lca j k := fun h => hjp (hlt (h ▸ hjk.2.1))
      exact hdiff (hκ ⟨hik.1, hcard _ i k hik.2.1 hik.2.2 hki.symm⟩
        ⟨hjk.1, hcard _ j k hjk.2.1 hjk.2.2 hkj.symm⟩ h1)
    by_cases h1 : parent i = lca i j
    · have h2 : parent j ≠ lca j i := by
        intro h2
        exact hne (by rw [h1, h2, hlca_comm])
      exact key j hj i hi (Ne.symm hij) hc.symm h2
        (hlca_comm i j ▸ hpar_le j _ hm.1 hm.2.2 hmj)
    · exact key i hi j hj hij hc h1 (hpar_le i _ hm.1 hm.2.1 hmi)
  · intro hpar i hi j hj k hk hij hc hki hkj
    have hp := hpar i hi j hj hij hc
    have hjpj : j ∈ parent j := (mem_filter.1 (hparMem j hj i hi (Ne.symm hij))).2.1
    have hipi : i ∈ parent i := (mem_filter.1 (hparMem i hi j hj hij)).2.1
    congr 1
    simp only [hlca]
    congr 1
    ext C
    simp only [mem_filter]
    constructor
    · rintro ⟨hC, hiC, hkC⟩
      have hne : C ≠ {i} := fun h => hki (by
        have : k ∈ ({i} : Finset α) := h ▸ hkC
        exact mem_singleton.1 this)
      have := hpar_le i C hC hiC hne
      rw [hp] at this
      exact ⟨hC, this hjpj, hkC⟩
    · rintro ⟨hC, hjC, hkC⟩
      have hne : C ≠ {j} := fun h => hkj (by
        have : k ∈ ({j} : Finset α) := h ▸ hkC
        exact mem_singleton.1 this)
      have := hpar_le j C hC hjC hne
      rw [← hp] at this
      exact ⟨hC, this hipi, hkC⟩

end Domains.Biology.Phylogenetics.LeafColoredBrownianMotionTree
