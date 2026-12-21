/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# A CW subset as a CW space

A classical CW structure on a subset $C$ of a Hausdorff space $X$ gives a CW structure on the
whole subspace $C$: the cells are those of $C$, and each characteristic map takes its values
in $C$. A subcomplex of a CW complex is thus a CW complex in its own right.

## References

* [A. Hatcher, *Algebraic Topology* (Chapter 0, p. 7)][hatcher2022online]: a subcomplex is a
  cell complex in its own right.
-/

@[expose] public section

noncomputable section

open Set Metric

universe u

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X]

/-- The characteristic map of an `n`-cell of a CW subset `C`, with values in the subspace `C`.
At a point where the original characteristic map takes a value outside `C`, which can only
happen off the closed unit ball, it takes instead the original map's value at the center `0`;
at every other point it takes the original map's value. -/
@[implicit_reducible]
def subspaceMap (C : Set X) [CWComplex C] (n : ℕ) (i : cell C n) :
    PartialEquiv (Fin n → ℝ) C where
  toFun z := by
    classical
    exact if h : map n i z ∈ C then ⟨map n i z, h⟩ else
      ⟨map n i 0,
        RelCWComplex.openCell_subset_complex n i (RelCWComplex.map_zero_mem_openCell n i)⟩
  invFun y := (map n i).symm y.val
  source := ball 0 1
  target := Subtype.val ⁻¹' (map n i).target
  map_source' z hz := by
    have hz' : z ∈ (map n i).source := by rwa [source_eq]
    have hC : map n i z ∈ C := RelCWComplex.openCell_subset_complex n i (mem_image_of_mem _ hz)
    simp only [mem_preimage, hC, ↓reduceDIte]
    exact (map n i).map_source hz'
  map_target' y hy := by
    rw [← source_eq n i]
    exact (map n i).map_target hy
  left_inv' z hz := by
    have hz' : z ∈ (map n i).source := by rwa [source_eq]
    have hC : map n i z ∈ C := RelCWComplex.openCell_subset_complex n i (mem_image_of_mem _ hz)
    simp only [hC, ↓reduceDIte]
    exact (map n i).left_inv hz'
  right_inv' y hy := by
    have hm : map n i ((map n i).symm y.val) = y.val := (map n i).right_inv hy
    have hC : map n i ((map n i).symm y.val) ∈ C := by rw [hm]; exact y.2
    apply Subtype.ext
    simp only [hC, ↓reduceDIte]
    exact hm

variable {C : Set X} [CWComplex C]

theorem val_subspaceMap {n : ℕ} {i : cell C n} {z : Fin n → ℝ} (hz : map n i z ∈ C) :
    (subspaceMap C n i z : X) = map n i z := by
  simp [subspaceMap, hz, ↓reduceDIte]

theorem val_subspaceMap_of_mem_closedBall {n : ℕ} {i : cell C n} {z : Fin n → ℝ}
    (hz : z ∈ closedBall 0 1) : (subspaceMap C n i z : X) = map n i z :=
  val_subspaceMap (RelCWComplex.closedCell_subset_complex n i (mem_image_of_mem _ hz))

theorem image_subspaceMap_closedBall (n : ℕ) (i : cell C n) :
    Subtype.val '' (subspaceMap C n i '' closedBall 0 1) = map n i '' closedBall 0 1 := by
  rw [image_image]
  exact image_congr fun z hz => val_subspaceMap_of_mem_closedBall hz

theorem image_subspaceMap_ball (n : ℕ) (i : cell C n) :
    Subtype.val '' (subspaceMap C n i '' ball 0 1) = map n i '' ball 0 1 := by
  rw [image_image]
  exact image_congr fun z hz => val_subspaceMap_of_mem_closedBall (ball_subset_closedBall hz)

variable [T2Space X]

variable (C) in
/-- **A CW subset is a CW space.** For a Hausdorff space $X$ and a subset $C$ with a classical
CW structure, the subspace $C$ carries the CW structure with the same cells, whose
characteristic maps are those of $C$, regarded as maps into $C$.

Source: [A. Hatcher, *Algebraic Topology* (Chapter 0, p. 7)][hatcher2022online], for a
subcomplex as a cell complex in its own right; the transfer to the subspace, for any CW subset,
is derived here. -/
@[instance_reducible]
def subspace : CWComplex (univ : Set C) where
  cell := cell C
  map := subspaceMap C
  source_eq _ _ := rfl
  continuousOn n i := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact (continuousOn n i).congr fun z hz => val_subspaceMap_of_mem_closedBall hz
  continuousOn_symm n i :=
    (continuousOn_symm n i).comp continuous_subtype_val.continuousOn fun _ hy => hy
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    have h1 : y.val ∈ openCell n i := by
      rw [openCell, ← image_subspaceMap_ball]; exact mem_image_of_mem _ hy
    have h2 : y.val ∈ openCell m j := by
      rw [openCell, ← image_subspaceMap_ball]; exact mem_image_of_mem _ hy'
    exact Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne hne) h1 h2
  mapsTo' n i := by
    obtain ⟨I, hI⟩ := CWComplex.mapsTo n i
    refine ⟨I, fun z hz => ?_⟩
    have hmem := hI hz
    simp only [mem_iUnion, exists_prop] at hmem ⊢
    obtain ⟨m, hm, j, hj, w, hw, hwz⟩ := hmem
    refine ⟨m, hm, j, hj, w, hw, ?_⟩
    apply Subtype.ext
    rw [val_subspaceMap_of_mem_closedBall hw, hwz,
      val_subspaceMap_of_mem_closedBall (sphere_subset_closedBall hz)]
  closed' A _ hA := by
    have hCc : IsClosed C := RelCWComplex.isClosed
    have hB : IsClosed (Subtype.val '' A) := by
      rw [CWComplex.closed C _ (by rintro _ ⟨y, -, rfl⟩; exact y.2)]
      intro n j
      have hcl := hCc.isClosedMap_subtype_val _ (hA n j)
      rwa [image_inter Subtype.val_injective, image_subspaceMap_closedBall] at hcl
    have := hB.preimage (continuous_subtype_val (p := (· ∈ C)))
    rwa [preimage_image_eq _ Subtype.val_injective] at this
  union' := by
    refine eq_univ_of_forall fun y => ?_
    have hy : y.val ∈ ⋃ (n : ℕ) (j : cell C n), closedCell n j := by
      rw [CWComplex.union]; exact y.2
    simp only [mem_iUnion] at hy ⊢
    obtain ⟨n, j, w, hw, hwy⟩ := hy
    refine ⟨n, j, w, hw, Subtype.ext ?_⟩
    rw [val_subspaceMap_of_mem_closedBall hw, hwy]

end Topology.CWComplex
