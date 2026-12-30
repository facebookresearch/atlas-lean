/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.MangoldtMean
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Algebra.Order.Floor

/-!
# A continuous envelope from prime powers

At each integer greater than one the jump of the prime-power sum cancels that of the term
containing the Chebyshev function. On `x > 1` the right derivatives retain the new term,
including at integers.
-/

namespace MetaMathlibExt.Robin

/-- Derivative of `log (log x)` on `x > 1`, given by `1/(x log x)`. -/
@[expose] public noncomputable def price (x : ℝ) : ℝ := (x * Real.log x)⁻¹

/-- Sum of `Λ(n)/(n log n)` over positive integers `n ≤ x`, with the term at one zero. -/
@[expose] public noncomputable def primePowerSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * price n

/-- Prime-power envelope centered by `log (log x) + γ`. -/
@[expose] public noncomputable def primeError (x : ℝ) : ℝ :=
  primePowerSum x + price x * (x - Chebyshev.psi x) - Real.log (Real.log x) -
    Real.eulerMascheroniConstant

/-- The weight `1/log x + 1/(log x)²`. For `x > 1` it multiplies the right derivative of the
smoothed mean to give that of the centered envelope. -/
@[expose] public noncomputable def logWeight (x : ℝ) : ℝ :=
  (Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2

/-- The price decreases weakly on `(1,∞)`. -/
public theorem price_antitone : AntitoneOn price (Set.Ioi 1) := by
  intro x hx y hy h
  have hx' : 0 < x := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  unfold price
  have hy' := zero_lt_one.trans hy
  exact (inv_le_inv₀ (mul_pos hy' (Real.log_pos hy)) (mul_pos hx' hl)).mpr
    (mul_le_mul h (Real.log_le_log hx' h) hl.le hy'.le)

/-- Subtracting the price of each prime factor, with multiplicity, selects
the positive parts of the weighted differences at every cutoff `N ≥ x > 1`. -/
public theorem primePowerSum_sub_price {x : ℝ} (hx : 1 < x) {N : ℕ} (hN : x ≤ N) :
    primePowerSum x - price x * Chebyshev.psi x =
      ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n * max 0 (price n - price x) := by
  rw [primePowerSum, Chebyshev.psi, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hle : ⌊x⌋₊ ≤ N := by exact_mod_cast (Nat.floor_le (zero_le_one.trans hx.le)).trans hN
  symm
  refine (Finset.sum_subset (Finset.Ioc_subset_Ioc le_rfl hle) ?_).symm.trans ?_
  · intro n hn hn'
    have hxn : x < (n : ℝ) := lt_of_not_ge fun h => hn' (Finset.mem_Ioc.mpr
      ⟨(Finset.mem_Ioc.mp hn).1, Nat.le_floor h⟩)
    rw [max_eq_left (sub_nonpos.mpr (price_antitone hx (hx.trans hxn) hxn.le)), mul_zero]
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn0, hnx⟩ := Finset.mem_Ioc.mp hn
    by_cases hn1 : n = 1
    · simp [hn1]
    have hp : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have h := price_antitone hp hx ((Nat.cast_le.mpr hnx).trans
      (Nat.floor_le (zero_le_one.trans hx.le)))
    rw [max_eq_right (sub_nonneg.mpr h)]
    ring

/-- The centered prime-power envelope is continuous for real `x > 1`. -/
public theorem continuousOn_primeError : ContinuousOn primeError (Set.Ioi 1) := by
  intro x hx
  obtain ⟨N, hN⟩ := exists_nat_gt x
  have hx' : 0 < x := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  let f := fun y : ℝ =>
    (∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n * max 0 (price n - price y)) +
      price y * y - Real.log (Real.log y) - Real.eulerMascheroniConstant
  have hf : ContinuousAt f x := by unfold f price; fun_prop (disch := positivity)
  refine ContinuousAt.continuousWithinAt (hf.congr ?_)
  filter_upwards [lt_mem_nhds hx, gt_mem_nhds hN] with y hy hy'
  dsimp only [f, primeError]
  rw [← primePowerSum_sub_price hy hy'.le]
  ring

/-- At every real `x > 1` the smoothed mean has right derivative `(ψ(x)-x)/x²`. -/
public theorem mangoldtMean_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivWithinAt mangoldtMean ((Chebyshev.psi x - x) / x ^ 2) (Set.Ici x) x := by
  have hx' := zero_lt_one.trans hx
  let a := ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (n : ℝ)⁻¹
  have hd := ((((hasDerivAt_id' x).inv hx'.ne').const_mul (Chebyshev.psi x)).const_sub a).sub
    (Real.hasDerivAt_log hx'.ne')
  have h := hd.add_const (1 + Real.eulerMascheroniConstant)
  rw [show -(Chebyshev.psi x * (-1 / x ^ 2)) - x⁻¹ = (Chebyshev.psi x - x) / x ^ 2
    by field_simp] at h
  refine h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Ici
  filter_upwards [Filter.tendsto_pure.mp (tendsto_floor_right_pure_floor x)] with y hy
  have hfloor : ⌊y⌋₊ = ⌊x⌋₊ := congrArg Int.toNat hy
  simp only [mangoldtMean, hfloor, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    a, Chebyshev.psi, Pi.inv_apply, Pi.sub_apply]

/-- At each real `x > 1`, the price has derivative `-logWeight x / x²`. -/
public theorem price_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt price (-logWeight x / x ^ 2) x := by
  have hx' := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have h := ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx'.ne')).inv
    (mul_pos hx' hl).ne'
  convert h using 1
  · rfl
  unfold logWeight
  simp only [Pi.mul_apply]
  field_simp

/-- The right derivative of the centered envelope at each `x > 1` is
`logWeight x` times the right derivative of the smoothed mean. -/
public theorem primeError_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivWithinAt primeError (logWeight x * ((Chebyshev.psi x - x) / x ^ 2)) (Set.Ici x) x := by
  have hx' := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hd := (((price_deriv hx).mul ((hasDerivAt_id' x).sub_const (Chebyshev.psi x))).const_add
    (primePowerSum x)).sub ((Real.hasDerivAt_log hx'.ne').log hl.ne')
  have h := hd.sub_const Real.eulerMascheroniConstant
  have he : -logWeight x / x ^ 2 * (x - Chebyshev.psi x) + price x * 1 - x⁻¹ / Real.log x =
      logWeight x * ((Chebyshev.psi x - x) / x ^ 2) := by
    unfold price
    field_simp
    ring
  rw [he] at h
  refine h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Ici
  filter_upwards [Filter.tendsto_pure.mp (tendsto_floor_right_pure_floor x)] with y hy
  have hfloor : ⌊y⌋₊ = ⌊x⌋₊ := congrArg Int.toNat hy
  simp only [primeError, primePowerSum, Chebyshev.psi, hfloor, Pi.mul_apply, Pi.sub_apply]

end MetaMathlibExt.Robin
