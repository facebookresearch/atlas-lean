/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.PrimePrefixes
public import MathlibExt.NumberTheory.RobinCriterion.SmoothedFormula
import MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsup

/-!
# An upper bound for the centered prime-power envelope under RH

Under the Riemann hypothesis, start at `x > 1` and add a constant to the smoothed mean to make
it nonnegative on `[x,∞)`. Subtracting the product of this shifted mean with the decreasing
logarithmic weight from the centered envelope gives a nondecreasing function. The logarithmic
form of Mertens' third theorem bounds it at infinity.
-/

namespace MathlibExt.NumberTheory

private theorem upper_limit {a : ℝ}
    (h : ∀ᶠ x in Filter.atTop, a ≤ MetaMathlibExt.Robin.primeError x) :
    a ≤ 0 := by
  have hm :=
    ArithmeticFunction.GronwallSigmaLimsupWanted.tendsto_sum_log_inv_one_sub_inv_sub_log_log
  have ht := (hm.sub_const Real.eulerMascheroniConstant).add
    Real.tendsto_log_atTop.inv_tendsto_atTop
  rw [sub_self, zero_add] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [h, Filter.eventually_gt_atTop 1] with x ha hx
  have hp : MetaMathlibExt.Robin.primePowerSum x ≤
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹) := by
    rw [MetaMathlibExt.Robin.primePowerSum_eq]
    exact Finset.sum_le_sum fun p h =>
      MetaMathlibExt.Robin.primePrefix_le (Nat.two_le_of_mem_primesLE h) _
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hq : MetaMathlibExt.Robin.price x * (x - Chebyshev.psi x) ≤ (Real.log x)⁻¹ := by
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Chebyshev.psi_nonneg _))
      (by unfold MetaMathlibExt.Robin.price; positivity)) ?_
    unfold MetaMathlibExt.Robin.price
    exact le_of_eq (by field_simp)
  unfold MetaMathlibExt.Robin.primeError at ha
  rw [Pi.inv_apply]
  linarith

end MathlibExt.NumberTheory

namespace MetaMathlibExt.Robin

private theorem logWeight_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt logWeight (-(1 + 2 * (Real.log x)⁻¹) * (x⁻¹ / Real.log x ^ 2)) x := by
  have hx' := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hd := (Real.hasDerivAt_log hx'.ne').inv hl.ne'
  have h := hd.add (hd.pow 2)
  change HasDerivAt logWeight _ x at h
  convert h using 1
  simp only [Pi.inv_apply]
  ring

private theorem comparison {x c : ℝ} (hx : 1 < x) (hc : ∀ y, x ≤ y → 0 ≤ mangoldtMean y + c) :
    primeError x ≤ logWeight x * (mangoldtMean x + c) := by
  let f := fun y => primeError y - logWeight y * (mangoldtMean y + c)
  let d := fun y : ℝ => (1 + 2 * (Real.log y)⁻¹) * (y⁻¹ / Real.log y ^ 2) *
    (mangoldtMean y + c)
  have hd (y : ℝ) (hy : x ≤ y) : HasDerivWithinAt f (d y) (Set.Ici y) y := by
    have hh := hx.trans_le hy
    have h := (primeError_deriv hh).sub ((logWeight_deriv hh).hasDerivWithinAt.mul
      ((mangoldtMean_deriv hh).add_const c))
    change HasDerivWithinAt f _ (Set.Ici y) y at h
    convert h using 1
    unfold d
    ring
  apply sub_nonpos.mp
  apply MathlibExt.NumberTheory.upper_limit
  filter_upwards [Filter.eventually_ge_atTop x] with y hy
  have hm : f x ≤ f y := by
    have hsub : Set.Icc x y ⊆ Set.Ioi 1 := fun _ h => hx.trans_le h.1
    have hcont : ContinuousOn f (Set.Icc x y) :=
      (continuousOn_primeError.mono hsub).sub
        ((show ContinuousOn logWeight (Set.Icc x y) from
          fun z hz => (logWeight_deriv (hsub hz)).continuousAt.continuousWithinAt).mul
          ((continuousOn_mangoldtMean.mono (hsub.trans Set.Ioi_subset_Ici_self)).add
            continuousOn_const))
    refine image_le_of_deriv_right_le_deriv_boundary (f := fun _ => f x) (f' := fun _ => 0)
      (B := f) (B' := d) continuousOn_const (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt)
      le_rfl hcont (fun z hz => hd z hz.1) ?_ (Set.right_mem_Icc.mpr hy)
    intro z hz
    have hz' := hx.trans_le hz.1
    have := Real.log_pos hz'
    have := zero_lt_one.trans hz'
    exact mul_nonneg (by positivity) (hc z hz.1)
  have := Real.log_pos (hx.trans_le hy)
  exact hm.trans (sub_le_self _ (mul_nonneg (by unfold logWeight; positivity) (hc y hy)))

/-- Under RH the centered prime-power envelope at every real `x > 1` is at most
`(1/log x + 1/log² x)(0.1/√x + 2.1/x)`. -/
public theorem primeError_le (rh : RiemannHypothesis) {x : ℝ} (hx : 1 < x) :
    primeError x ≤ logWeight x * (0.1 / Real.sqrt x + 2.1 / x) := by
  have hh : ∀ y, x ≤ y → 0 ≤ mangoldtMean y + 1 / 20 / Real.sqrt x := by
    intro y hy
    have hl := (mangoldtMean_bounds rh (hx.le.trans hy)).1
    have hx' := zero_lt_one.trans hx
    have hb := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 20)
      (Real.sqrt_pos.mpr hx') (Real.sqrt_le_sqrt hy)
    linarith
  have hl := Real.log_pos hx
  refine (comparison hx hh).trans (mul_le_mul_of_nonneg_left ?_ (by unfold logWeight; positivity))
  exact (add_le_add_left (mangoldtMean_bounds rh hx.le).2 _).trans (le_of_eq (by ring))

end MetaMathlibExt.Robin
