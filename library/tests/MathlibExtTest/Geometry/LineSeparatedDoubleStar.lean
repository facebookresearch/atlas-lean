/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.LineSeparatedDoubleStar

/-!
# A three-site double star

For the vertical separator `x = 0`, check the tree property, the three possible adjacencies
and which of the two edges meets the separator.
-/

open EuclideanGeometry MathlibExt.Geometry

namespace MathlibExtTest.Geometry.LineSeparatedDoubleStar

private noncomputable def sites : Finset ℝ² := {!₂[2, 0], !₂[-2, 0], !₂[-2, 3]}

private lemma generalPosition : NonTrilinear (sites : Set ℝ²) := by
  let a : ℝ² := !₂[2, 0]
  let b : ℝ² := !₂[-2, 0]
  let c : ℝ² := !₂[-2, 3]
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun p : ℝ² => p 0) h
    norm_num [a, b] at this
  apply (Set.triplewise_set_pred_iff (P := fun S => ¬ Collinear ℝ S)).mpr
  intro S hS hcard
  have heq : (sites : Set ℝ²) = {a, b, c} := by simp [sites, a, b, c]
  rw [heq] at hS
  have hle : ({a, b, c} : Set ℝ²).ncard ≤ S.ncard := by
    rw [hcard]
    exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by simp)) _)
  rw [Set.eq_of_subset_of_ncard_le hS hle]
  intro h
  have hc : c ∈ line[ℝ, a, b] := h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hc
  have := congrArg (fun p : ℝ² => p 1) ht
  norm_num [AffineMap.lineMap_apply_module, a, b, c] at this

example :
    let L : ℝ² →ᵃ[ℝ] ℝ := (EuclideanSpace.projₗ 0).toAffineMap
    let u : sites := ⟨!₂[2, 0], by simp [sites]⟩
    let v : sites := ⟨!₂[-2, 0], by simp [sites]⟩
    let w : sites := ⟨!₂[-2, 3], by simp [sites]⟩
    let T := lineSeparatedDoubleStar L u v
    T.IsTree ∧ T.Adj u v ∧ T.Adj v w ∧ ¬ T.Adj u w ∧
      (∃ p ∈ segment ℝ u.val v.val, L p = 0) ∧ ¬ ∃ p ∈ segment ℝ v.val w.val, L p = 0 := by
  intro L u v w T
  have hL : ∀ x : sites, L x ≠ 0 := by
    rintro ⟨x, hx⟩
    change x 0 ≠ 0
    simp only [sites, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  have hu : 0 < L u := by change (0 : ℝ) < 2; norm_num
  have hv : L v < 0 := by change (-2 : ℝ) < 0; norm_num
  have hw : L w < 0 := by change (-2 : ℝ) < 0; norm_num
  have hvw : v ≠ w := by
    intro h
    have he := congrArg (fun x : sites => x.val 1) h
    change (0 : ℝ) = 3 at he
    norm_num at he
  obtain ⟨ht, _, _, hr, meet⟩ := lineSeparatedDoubleStar_spec generalPosition L hL u v hu hv
  have hs : T.Adj v w := ⟨hvw, .inl (.inr ⟨rfl, hw⟩)⟩
  refine ⟨ht, hr, hs, ?_, (meet u v hr).mpr rfl, ?_⟩
  · have hwu : w ≠ u := fun h => hw.not_ge (h.symm ▸ hu.le)
    simp [T, lineSeparatedDoubleStar, SimpleGraph.fromRel_adj, hr.ne, hvw.symm, hw.not_gt, hwu]
  · rw [meet v w hs, Sym2.eq_iff]
    exact fun h => h.elim (fun e => hr.ne e.1.symm) (fun e => hw.not_ge (e.2.symm ▸ hu.le))

end MathlibExtTest.Geometry.LineSeparatedDoubleStar
