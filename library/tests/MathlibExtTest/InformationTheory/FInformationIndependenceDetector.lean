/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FInformationIndependenceDetector

open Set
open scoped BigOperators
open MathlibExt.InformationTheory.FDivergence (fDiv)

example {c : ℝ} (hc : 1 ≤ c) :
    (∀ (m n : ℕ) (P : Fin m × Fin n → ℝ),
      (∀ z, 0 < P z) → (∑ z, P z) = 1 →
      let Q := fun z : Fin m × Fin n => (∑ j, P (z.1,j)) * ∑ i, P (i,z.2)
      (fDiv (fun x => max (x-c) 0) P Q = 0 ↔ P = Q)) ↔ c = 1 := by
  have hcv : ConvexOn ℝ (Ioi 0) (fun x : ℝ => max (x-c) 0) := by
    simpa only [Pi.sup_def, Pi.add_def, id_eq, sub_eq_add_neg] using
      ((convexOn_id (convex_Ioi (0:ℝ))).add_const (-c)).sup
        (convexOn_const 0 (convex_Ioi (0:ℝ)))
  rw [InformationTheory.f_information_independence_detector _ hcv
    (fun _ _ => le_max_right _ _) (max_eq_right (sub_nonpos.mpr hc))]
  constructor
  · intro h
    by_contra hne
    have hc' : 1 < c := lt_of_le_of_ne hc (Ne.symm hne)
    let t := min (1/2:ℝ) ((c-1)/2)
    have ht : 0 < t := lt_min (by norm_num) (by linarith only [hc'])
    have ht₁ : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htc : t ≤ (c-1)/2 := min_le_right _ _
    have hminus : 1-t-c ≤ 0 := by linarith only [hc, ht]
    have hplus : 1+t-c ≤ 0 := by linarith only [htc, hc]
    have hbad := h t ⟨ht, ht₁⟩
    simp only [max_eq_right hminus, max_eq_right hplus, add_zero, lt_self_iff_false] at hbad
  · rintro rfl t ht
    have hminus : 1-t-1 ≤ 0 := by linarith only [ht.1]
    have hplus : 1+t-1 = t := by ring
    simpa only [max_eq_right hminus, hplus, max_eq_left ht.1.le, zero_add] using ht.1
