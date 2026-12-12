/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HaploidGenomeReconstruction

/-!
# Tests for haploid single-cell 3D genome reconstruction

Each definition of `Domains.Biology.Omics.HaploidGenomeReconstruction` is checked by unfolding
it on three beads on a line at positions `0, 1, 3` (`beads`).

* `contactMatrix`: with threshold `3/2` only beads `0, 1` are in contact; with threshold `2`
  the boundary pair `1, 2` (distance exactly `2`) is also in contact; the diagonal is `0`.
* `measuredDistances`: on the backbone path the edges carry `1` and `2` and the non-edge `0, 2`
  carries `0`.
* `IsIdentifiable`: the backbone path alone does not identify the beads (folding bead `2`
  back to `-1` keeps both backbone distances), while the complete data graph does.
* `HaploidStructure`: the beads form a haploid structure of three beads in dimension `1`.
-/

@[expose] public section

namespace DomainsTest.Biology.Omics.HaploidGenomeReconstruction

open Domains.Biology.Omics.HaploidGenomeReconstruction SimpleGraph

/-- **Bead positions in `ℝ^1`.** The point of `ℝ^1` with coordinate `x`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.2 (bead positions). -/
noncomputable def pt (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]

/-- **Distance between beads on the line.** `dist (pt x) (pt y) = |x - y|`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.2 (bead positions). -/
theorem dist_pt (x y : ℝ) : dist (pt x) (pt y) = |x - y| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
  rfl

/-- **Three beads at `0, 1, 3`.** A haploid structure of three beads on a line.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.2 (bead positions). -/
noncomputable def beads : HaploidStructure 3 1 := fun i ↦ pt (![0, 1, 3] i)

example : contactMatrix (3 / 2) beads 0 1 = 1 := by
  simp [contactMatrix, beads, dist_pt]; norm_num
example : contactMatrix (3 / 2) beads 1 2 = 0 := by
  simp [contactMatrix, beads, dist_pt]; norm_num
example : contactMatrix 2 beads 1 2 = 1 := by
  simp [contactMatrix, beads, dist_pt]; norm_num
example : contactMatrix 2 beads 0 2 = 0 := by
  simp [contactMatrix, beads, dist_pt]; norm_num
example : contactMatrix 2 beads 1 1 = 0 := by
  simp [contactMatrix]

example : measuredDistances (pathGraph 3) beads 0 1 = 1 := by
  simp [measuredDistances, beads, dist_pt, pathGraph_adj]
example : measuredDistances (pathGraph 3) beads 2 1 = 2 := by
  simp [measuredDistances, beads, dist_pt, pathGraph_adj]; norm_num
example : measuredDistances (pathGraph 3) beads 0 2 = 0 := by
  simp [measuredDistances, pathGraph_adj]

/-- **Folded beads.** The beads at `0, 1, -1`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 4.2 (known backbone distances). -/
noncomputable def foldedBeads : HaploidStructure 3 1 := fun i ↦ pt (![0, 1, -1] i)

/-- **The backbone alone does not identify the beads.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 4.2 (known backbone distances) and Table 1. -/
theorem not_isIdentifiable_path : ¬ IsIdentifiable (pathGraph 3) beads := by
  intro h
  have hdata : measuredDistances (pathGraph 3) foldedBeads =
      measuredDistances (pathGraph 3) beads := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [measuredDistances, beads, foldedBeads, dist_pt, pathGraph_adj] <;> norm_num
  have h02 := congruent_iff_dist_eq.mp (h foldedBeads hdata) 0 2
  simp [beads, foldedBeads, dist_pt] at h02

/-- **The complete data graph identifies the beads, by unfolding.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 4.3 (equality constraints) and Table 1. -/
theorem isIdentifiable_top : IsIdentifiable (⊤ : SimpleGraph (Fin 3)) beads := by
  intro Y hY
  refine congruent_iff_dist_eq.mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · have := congrFun (congrFun hY i) j
    simpa [measuredDistances, hij] using this

end DomainsTest.Biology.Omics.HaploidGenomeReconstruction
