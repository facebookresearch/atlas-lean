/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.GammaKernel
public import MathlibExt.NumberTheory.RobinCriterion.TailIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The nonoscillating part of the smoothed explicit formula

For `x ≥ 1` the differences of powers are nonnegative. A telescoping majorant bounds their
series by `1/(2x)`, and elementary bounds on `log(4π)` put the full contribution in
`[0, 2.1/x]`.
-/

namespace MetaMathlibExt.Robin

/-- The difference of powers indexed by `m = j+1`, with coefficient `1/(2m(2m+1))`. -/
@[expose] public noncomputable def gammaTerm (j : ℕ) (x : ℝ) : ℝ :=
  (x ^ (-(1 : ℝ)) - x ^ (-(2 * (j + 1 : ℝ) + 1))) /
    (2 * (j + 1 : ℝ) * (2 * (j + 1 : ℝ) + 1))

/-- The sum of the differences of powers with the additional term
`(log(4π)-1)/x` from the constant part of the transform. -/
@[expose] public noncomputable def gammaTail (x : ℝ) : ℝ :=
  (Real.log (4 * Real.pi) - 1) * x ^ (-(1 : ℝ)) + ∑' j, gammaTerm j x

private noncomputable def majorant (j : ℕ) : ℝ :=
  (1 / (j + 1 : ℝ) - 1 / ((j + 1 : ℕ) + 1 : ℝ)) / 2

private theorem majorant_sum : HasSum majorant (1 / 2) := by
  apply HasSum.div_const _ 2
  refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).mpr ?_
  · intro i
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
  · simp_rw [Finset.sum_range_sub' (fun j : ℕ => 1 / (j + 1 : ℝ))]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem term_bounds (j : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ gammaTerm j x ∧ gammaTerm j x ≤ majorant j / x := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hk := Nat.cast_nonneg (α := ℝ) j
  unfold gammaTerm
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hx (by linarith)))
      (by positivity)
  · refine (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg hx'.le _)) (by positivity)).trans ?_
    rw [Real.rpow_neg_one]
    unfold majorant
    push_cast
    field_simp
    linarith

private theorem term_majorized (j : ℕ) {x : ℝ} (hx : 1 ≤ x) : ‖gammaTerm j x‖ ≤ majorant j := by
  obtain ⟨hp, hb⟩ := term_bounds j hx
  rw [Real.norm_of_nonneg hp]
  have h := (le_div_iff₀ (zero_lt_one.trans_le hx)).mp (hp.trans hb)
  rw [zero_mul] at h
  exact hb.trans (div_le_self h hx)

/-- For every real `x ≥ 1` the nonoscillating part lies in `[0, 2.1/x]`. -/
public theorem gammaTail_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ gammaTail x ∧ gammaTail x ≤ 2.1 / x := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hl : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_d4])
  have hu := Real.log_le_sub_one_of_pos (show 0 < Real.pi / 3 by positivity)
  rw [Real.log_div Real.pi_pos.ne' (by norm_num)] at hu
  have h4 : Real.log (4 * Real.pi) = Real.log 2 + Real.log 2 + Real.log Real.pi := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) Real.pi_pos.ne',
      Real.log_mul (by norm_num) (by norm_num)]
  have hp : 0 ≤ Real.log (4 * Real.pi) - 1 := by linarith [Real.log_two_gt_d9]
  rw [gammaTail, Real.rpow_neg_one, ← div_eq_mul_inv]
  constructor
  · exact add_nonneg (by positivity) (tsum_nonneg fun j => (term_bounds j hx).1)
  · have hs := majorant_sum.summable.div_const x
    have hb := Summable.tsum_le_tsum (fun j => (term_bounds j hx).2)
      (hs.of_nonneg_of_le (fun j => (term_bounds j hx).1) (fun j => (term_bounds j hx).2)) hs
    refine (add_le_add_right hb _).trans ?_
    rw [tsum_div_const, majorant_sum.tsum_eq, ← add_div]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.pi_lt_d4, Real.log_two_lt_d9, Real.log_three_lt_d9]) hx'.le

/-- The nonoscillating part is continuous on `[1,∞)`. -/
public theorem continuousOn_gammaTail : ContinuousOn gammaTail (Set.Ici 1) := by
  have hp (a : ℝ) : ContinuousOn (fun x : ℝ => x ^ a) (Set.Ici 1) :=
    continuousOn_id.rpow_const fun _ hx => Or.inl (zero_lt_one.trans_le hx).ne'
  refine (continuousOn_const.mul (hp _)).add
    (continuousOn_tsum (s := Set.Ici 1) (f := gammaTerm) ?_
      majorant_sum.summable (fun j _ hx => term_majorized j hx))
  exact fun _ => ((hp _).sub (hp _)).div_const _

private theorem term_integral {s : ℝ} (hs : 1 < s) (j : ℕ) :
    HasTailIntegral (gammaTerm j) s (1 / (s * (2 * (j + 1 : ℝ) + 1) * (2 * (j + 1 : ℝ) + s))) := by
  have hj := Nat.cast_nonneg (α := ℝ) j
  have : 0 < s := by linarith
  have h := (HasTailIntegral.power (s := s) (b := 1) (by linarith)).sub
    (.power (b := 2 * (j + 1 : ℝ) + 1) (by linarith))
  refine (h.scale (2 * (j + 1 : ℝ) * (2 * (j + 1 : ℝ) + 1))⁻¹).congr ?_ ?_
  · intro x _
    simp [gammaTerm, div_eq_inv_mul]
  · rw [add_sub_cancel_right, show s + (2 * (j + 1 : ℝ) + 1) - 1 =
        2 * (j + 1 : ℝ) + s by ring]
    field_simp
    ring

/-- For real `s > 1` the integral of the nonoscillating part against `x^(-s)` on `(1,∞)`
converges absolutely to `(log(4π)-1)/s` plus the digamma series. -/
public theorem gammaTail_integral {s : ℝ} (hs : 1 < s) :
    HasTailIntegral gammaTail s
      ((Real.log (4 * Real.pi) - 1) / s +
        ((logDeriv RiemannXi.riemannXi s).re - (logDeriv riemannZeta s).re -
        (1 / (s - 1) + 1 - Real.log (4 * Real.pi) / 2 - Real.eulerMascheroniConstant / 2)) /
        (s * (s - 1))) := by
  have h := HasTailIntegral.nonneg_series (term_integral hs)
    (fun j _ hx => (term_bounds j hx.le).1) (gammaKernel_hasSum hs)
  exact (((HasTailIntegral.power (s := s) (b := 1) (by linarith)).scale
    (Real.log (4 * Real.pi) - 1)).add h).congr (fun _ _ => rfl) (by rw [add_sub_cancel_right]; ring)

end MetaMathlibExt.Robin
