/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.PartialHomeomorph.Basic

/-!
# Disjoint unions of CW complexes

The disjoint union of a family of Hausdorff spaces, each with a classical CW structure on the
whole space, carries the CW structure whose cells are the cells of the summands, with their
characteristic maps followed by the inclusions of the summands.

## References

* [A. Hatcher, *Algebraic Topology* (Chapter 0, “Wedge Sum”, p. 10)][hatcher2022online], which
  regards the disjoint union of cell complexes as a cell complex.
-/

@[expose] public section

noncomputable section

open Set Metric

universe u

namespace Topology.CWComplex

variable {ι : Type u} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
  [∀ i, CWComplex (univ : Set (X i))]

/-- The characteristic map of an `n`-cell of a summand, followed by the inclusion of that
summand into the disjoint union. -/
def sigmaMap (n : ℕ) (c : Σ i, cell (univ : Set (X i)) n) :
    PartialEquiv (Fin n → ℝ) (Σ i, X i) :=
  haveI : Nonempty (X c.1) := ⟨map n c.2 0⟩
  (map n c.2).trans (IsEmbedding.sigmaMk.toPartialHomeomorph (Sigma.mk c.1)).toPartialEquiv

theorem sigmaMap_apply (n : ℕ) (c : Σ i, cell (univ : Set (X i)) n) (z : Fin n → ℝ) :
    sigmaMap n c z = ⟨c.1, map n c.2 z⟩ := by
  simp [sigmaMap]

theorem coe_sigmaMap (n : ℕ) (c : Σ i, cell (univ : Set (X i)) n) :
    (sigmaMap n c : (Fin n → ℝ) → Σ i, X i) = Sigma.mk c.1 ∘ map n c.2 :=
  funext (sigmaMap_apply n c)

theorem sigmaMap_source (n : ℕ) (c : Σ i, cell (univ : Set (X i)) n) :
    (sigmaMap n c).source = ball 0 1 := by
  simp [sigmaMap, PartialEquiv.trans_source, source_eq]

theorem image_sigmaMap (n : ℕ) (c : Σ i, cell (univ : Set (X i)) n) (s : Set (Fin n → ℝ)) :
    sigmaMap n c '' s = Sigma.mk c.1 '' (map n c.2 '' s) := by
  rw [coe_sigmaMap, image_comp]

variable [∀ i, T2Space (X i)]

/-- **A disjoint union of CW complexes is a CW complex.** For a family of Hausdorff spaces
$X_i$, each with a classical CW structure on all of $X_i$, the disjoint union
$\coprod_i X_i$ carries the CW structure whose $n$-cells are the pairs of an index $i$ and an
$n$-cell of $X_i$, with characteristic map that of the cell followed by the inclusion of $X_i$.

Source: [A. Hatcher, *Algebraic Topology* (Chapter 0, “Wedge Sum”, p. 10)][hatcher2022online],
which uses the disjoint union of cell complexes as a cell complex; the cell structure is
derived here. -/
@[instance_reducible]
def sigma : CWComplex (univ : Set (Σ i, X i)) where
  cell n := Σ i, cell (univ : Set (X i)) n
  map := sigmaMap
  source_eq := sigmaMap_source
  continuousOn n c := by
    rw [coe_sigmaMap]
    exact continuous_sigmaMk.comp_continuousOn (continuousOn n c.2)
  continuousOn_symm n c := by
    have : Nonempty (X c.1) := ⟨map n c.2 0⟩
    simp only [sigmaMap, PartialEquiv.coe_trans_symm, PartialEquiv.trans_target]
    exact (continuousOn_symm n c.2).comp
      ((IsEmbedding.sigmaMk.toPartialHomeomorph (Sigma.mk c.1)).continuousOn_symm.mono
        inter_subset_left) fun _ hy => hy.2
  pairwiseDisjoint' := by
    rintro ⟨n, ⟨i, c⟩⟩ - ⟨m, ⟨i', c'⟩⟩ - hne
    simp only [Function.onFun]
    rw [image_sigmaMap, image_sigmaMap]
    by_cases hii : i = i'
    · subst hii
      have hne' : (⟨n, c⟩ : Σ n, cell (univ : Set (X i)) n) ≠ ⟨m, c'⟩ := by
        intro h; apply hne; cases h; rfl
      exact (disjoint_image_iff sigma_mk_injective).mpr
        (RelCWComplex.disjoint_openCell_of_ne hne')
    · rw [Set.disjoint_left]
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
      exact hii (congrArg Sigma.fst h).symm
  mapsTo' n c := by
    obtain ⟨I, hI⟩ := CWComplex.mapsTo n c.2
    refine ⟨fun m => (I m).map ⟨Sigma.mk c.1, sigma_mk_injective⟩, fun z hz => ?_⟩
    have hmem := hI hz
    simp only [mem_iUnion, exists_prop] at hmem ⊢
    obtain ⟨m, hm, j, hj, w, hw, hwz⟩ := hmem
    refine ⟨m, hm, ⟨c.1, j⟩, Finset.mem_map_of_mem _ hj, w, hw, ?_⟩
    rw [sigmaMap_apply, sigmaMap_apply, hwz]
  closed' A _ hA := by
    rw [isClosed_sigma_iff]
    intro i
    rw [CWComplex.closed (univ : Set (X i)) _ (subset_univ _)]
    intro n c
    have h := (hA n ⟨i, c⟩).preimage (continuous_sigmaMk (σ := X) (i := i))
    rwa [image_sigmaMap, preimage_inter, preimage_image_eq _ sigma_mk_injective] at h
  union' := by
    refine eq_univ_of_forall fun ⟨i, x⟩ => ?_
    have hx : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set (X i)) n), closedCell n j := by
      rw [CWComplex.union]; trivial
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨n, j, w, hw, hwx⟩ := hx
    exact ⟨n, ⟨i, j⟩, w, hw, by rw [sigmaMap_apply, hwx]⟩

end Topology.CWComplex
