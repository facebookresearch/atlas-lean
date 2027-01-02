/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.LeastCommonMultiple
import MathlibExt.NumberTheory.RobinCriterion.LargeReduction
import MathlibExt.NumberTheory.RobinCriterion.ThetaRange
import MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsup

/-!
# The centered prime-power envelope at infinity

The logarithmic Mertens limit and the linear Chebyshev bound give convergence to zero.
Assuming Robin's strict inequality at every natural number above 5040, the initial least
common multiples and a tangent estimate give the upper bound `8/√x` for `x ≥ 1000`.
-/

namespace MathlibExt.NumberTheory

private theorem sum_limit :
    Filter.Tendsto (fun x => MetaMathlibExt.Robin.primePowerSum x - Real.log (Real.log x))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have h :=
    ArithmeticFunction.GronwallSigmaLimsupWanted.tendsto_sum_log_inv_one_sub_inv_sub_log_log
  have hl := h.sub ((tendsto_const_nhds (x := (8 : ℝ))).div_atTop Real.tendsto_sqrt_atTop)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    obtain ⟨h₁, _, h₂⟩ := MetaMathlibExt.Robin.primePowerSum_sandwich hx
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    exact sub_le_sub_right (MetaMathlibExt.Robin.primePowerSum_sandwich hx).2.1 _

end MathlibExt.NumberTheory

namespace MetaMathlibExt.Robin

/-- The centered prime-power envelope tends to zero at positive infinity. -/
public theorem primeError_tendsto :
    Filter.Tendsto primeError Filter.atTop (nhds 0) := by
  have hs := MathlibExt.NumberTheory.sum_limit.sub_const Real.eulerMascheroniConstant
  rw [sub_self] at hs
  have hl := hs.sub ((tendsto_const_nhds (x := Real.log 4 + 4)).div_atTop Real.tendsto_log_atTop)
  have hu := hs.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    have hx' := zero_lt_one.trans hx
    have hp := Real.log_pos hx
    have hb := mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hx'.le)
      (show 0 ≤ price x by unfold price; positivity)
    rw [show price x * ((Real.log 4 + 4) * x) = (Real.log 4 + 4) / Real.log x by
      unfold price; field_simp] at hb
    unfold primeError
    linarith [show 0 ≤ price x * x by unfold price; positivity]
  · filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    have hx' := zero_lt_one.trans hx
    have hp := Real.log_pos hx
    have hb := mul_nonneg (show 0 ≤ price x by unfold price; positivity)
      (Chebyshev.psi_nonneg x)
    have he : price x * x = 1 / Real.log x := by unfold price; field_simp
    unfold primeError
    linarith

private theorem tangent {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    Real.log (Real.log y) ≤ Real.log (Real.log x) + price x * (y - x) := by
  have hx0 := zero_lt_one.trans hx
  have hy0 := zero_lt_one.trans hy
  have hl := Real.log_pos hx
  have hl' := Real.log_pos hy
  have ha := Real.log_le_sub_one_of_pos (div_pos hl' hl)
  have hb := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hl'.ne' hl.ne'] at ha
  rw [Real.log_div hy0.ne' hx0.ne'] at hb
  have hc := div_le_div_of_nonneg_right hb hl.le
  rw [sub_div, div_self hl.ne'] at hc
  rw [show price x * (y - x) = (y / x - 1) / Real.log x by unfold price; field_simp]
  linarith

/-- If Robin's strict inequality holds at every natural number above 5040,
the centered prime-power envelope is at most `8/√x` at all real `x ≥ 1000`. -/
public theorem primeError_of_robin
    (h : ∀ n : ℕ, 5040 < n → (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n))
    {x : ℝ} (hx : 1000 ≤ x) : primeError x ≤ 8 / Real.sqrt x := by
  let n := Nat.lcmUpto ⌊x⌋₊
  have he : Real.log n = Chebyshev.psi x := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have hp : 800 < Chebyshev.psi x := by
    linarith [(theta_range hx).1, Chebyshev.theta_le_psi x]
  have hn : 5040 < n := by
    by_contra! hle
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
    have hb := Real.log_le_log hn' (show (n : ℝ) ≤ 2 ^ 13 by
      exact_mod_cast (show n ≤ 2 ^ 13 by omega))
    rw [Real.log_pow] at hb
    push_cast at hb
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h1 : 1 < x := by linarith
  have h2 : 1 < Chebyshev.psi x := by linarith
  have hb := (logSigma_lt_iff (Nat.lcmUpto_pos _) (show 1 < Real.log n by rwa [he])).mpr
    (h n hn)
  rw [he] at hb
  obtain ⟨_, h₃, h₄⟩ := primePowerSum_sandwich h1.le
  unfold primeError
  linarith [tangent h1 h2]

end MetaMathlibExt.Robin
