/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.RingTheory.Algebraic.Basic
import MathlibExt.NumberTheory.RothAuxiliary

/-!
# Bounded gaps between fixed multiples of fourth powers

If `D * v^4 < A * u^4` and the gap stays bounded, then for large `v`
the ratio `u/v` approximates the positive fourth root of `D/A` with
error below `1/v^3`. Finiteness of these approximations bounds `v`
even when `u/v` is not in lowest terms.
-/

open MathlibExt.NumberTheory.RothAuxiliary

namespace MathlibExt.NumberTheory.SmoothNumberGaps

/-- Use `finite_of_divisible_approximations` with no divisibility conditions
and ε = 1 for a real algebraic number. Bounding the reciprocal of the error
also controls denominators before reduction in each strict upper approximation. -/
private theorem bound_denominators {α : ℝ} (ha : IsAlgebraic ℚ α) :
    ∃ M : ℕ, ∀ u v : ℕ, 0 < v → α < (u : ℝ) / v →
      (u : ℝ) / v - α < 1 / (v : ℝ) ^ 3 → v ≤ M := by
  have hf : {q : ℚ | |α - q| < 1 / (q.den : ℝ) ^ 3}.Finite := by
    have h := finite_of_divisible_approximations α ha 1 zero_lt_one le_rfl
      (∅ : Finset Unit) (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (by simp) (by simp) (by norm_num)
    norm_num [Real.rpow_ofNat] at h ⊢
    exact h
  obtain ⟨C, hC⟩ := (hf.image (fun q : ℚ => ((q : ℝ) - α)⁻¹)).bddAbove
  obtain ⟨M, hM⟩ := exists_nat_gt C
  refine ⟨M, fun u v hv hlo hhi => ?_⟩
  let q : ℚ := u / (v : ℚ)
  have hq : (q : ℝ) = u / (v : ℝ) := by simp [q]
  have hd : q.den ≤ v := by
    apply Nat.le_of_dvd hv
    simpa [Int.natCast_dvd_natCast, Rat.divInt_eq_div, q] using Rat.den_dvd u v
  have hm : ((q : ℝ) - α)⁻¹ ≤ C := by
    apply hC
    refine ⟨q, ?_, rfl⟩
    change |α - (q : ℝ)| < _
    rw [abs_sub_comm, hq, abs_of_pos (sub_pos.mpr hlo)]
    exact hhi.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))
  rw [hq] at hm
  rw [one_div, lt_inv_comm₀ (sub_pos.mpr hlo) (by positivity)] at hhi
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  exact Nat.cast_le (α := ℝ) |>.mp <|
    (le_self_pow₀ hv' (by decide : 3 ≠ 0)).trans (hhi.le.trans (hm.trans hM.le))

private theorem fourth_root_estimate {A D H u v α : ℝ}
    (hA : 0 < A) (hv : 0 < v) (hu : 0 ≤ u) (ha : 0 < α) (he : α ^ 4 = D / A)
    (hlo : D * v ^ 4 < A * u ^ 4) (hhi : A * u ^ 4 ≤ D * v ^ 4 + H)
    (hlarge : H / (A * α ^ 3) < v) :
    α < u / v ∧ u / v - α < 1 / v ^ 3 := by
  have hα : α < u / v := by
    rw [← pow_lt_pow_iff_left₀ ha.le (div_nonneg hu hv.le) (by decide : 4 ≠ 0),
      he, div_pow, div_lt_div_iff₀ hA (by positivity), mul_comm (u ^ 4)]
    exact hlo
  have hdiff : (u / v - α) * α ^ 3 ≤ (u / v) ^ 4 - α ^ 4 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hα.le 3) (div_nonneg hu hv.le)
    linarith only [h]
  have heq : ((u / v) ^ 4 - α ^ 4) * (A * v ^ 4) = A * u ^ 4 - D * v ^ 4 := by
    rw [he]
    field_simp
  have h := mul_le_mul_of_nonneg_right hdiff (by positivity : 0 ≤ A * v ^ 4)
  rw [heq] at h
  rw [div_lt_iff₀ (by positivity)] at hlarge
  refine ⟨hα, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ v * (A * α ^ 3))
  linarith only [h, hhi, hlarge]

/-- For fixed positive natural coefficients `A,D` and a natural gap bound
`H`, the smaller term `D v⁴` is bounded among natural `u,v` satisfying
`D v⁴ < A u⁴ ≤ D v⁴ + H`. -/
public theorem fourth_power_gap_bound {A D : ℕ} (hA : 0 < A) (hD : 0 < D) (H : ℕ) :
    ∃ N : ℕ, ∀ u v : ℕ, D * v ^ 4 < A * u ^ 4 → A * u ^ 4 ≤ D * v ^ 4 + H →
      D * v ^ 4 ≤ N := by
  let α := Real.sqrt (Real.sqrt ((D : ℝ) / A))
  have hα : 0 < α := by unfold α; positivity
  have he : α ^ 4 = (D : ℝ) / A := by
    unfold α
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
  have ha : IsAlgebraic ℚ α := by
    apply IsAlgebraic.of_pow (by decide : 0 < 4)
    rw [he]
    simpa using (isAlgebraic_ratCast (A := ℝ) ℚ ((D : ℚ) / A))
  obtain ⟨M, hM⟩ := bound_denominators ha
  obtain ⟨V, hV⟩ := exists_nat_gt ((H : ℝ) / (A * α ^ 3))
  refine ⟨D * (max V M) ^ 4, fun u v hlo hhi => ?_⟩
  suffices v ≤ max V M by gcongr
  by_cases hv : v ≤ V
  · exact le_max_of_le_left hv
  have hv' : 0 < v := by omega
  have hlarge := hV.trans (Nat.cast_lt.mpr (not_le.mp hv))
  have h := fourth_root_estimate (u := u) (v := v) (by positivity) (by positivity)
    (by positivity) hα he (by exact_mod_cast hlo) (by exact_mod_cast hhi) hlarge
  exact le_max_of_le_right (hM u v hv' h.1 h.2)

end MathlibExt.NumberTheory.SmoothNumberGaps
