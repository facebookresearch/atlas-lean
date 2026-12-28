/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.CalzadoTotientsFifthToHalf
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Reciprocal sums on prime bands with integer-power endpoints

The constant in the reciprocal-prime Mertens estimate cancels between the two endpoints.
Thus each of finitely many fixed, nonempty intervals of exponents supplies positive mass.
-/

open Filter Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

open MetaMathlibExt.calzado_sum_inv_totient_fifth_to_half_tendsto in
/-- For positive integer exponents `a ≤ b`, the reciprocal sum over primes in `(x^a,x^b]`
tends to `log b - log a` as the natural base `x` tends to infinity. -/
public theorem tendsto_prime_band_mass {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x : ℕ ↦ ∑ p ∈ (x ^ b).primesLE \ (x ^ a).primesLE, (p : ℝ)⁻¹)
      atTop (𝓝 (Real.log b - Real.log a)) := by
  obtain ⟨C, hC⟩ := exists_tendsto_sum_prime_recip_sub_loglog
  have hb := ha.trans_le hab
  have hlim := ((hC.comp (tendsto_pow_atTop (α := ℕ) hb.ne')).sub
    (hC.comp (tendsto_pow_atTop (α := ℕ) ha.ne'))).add
      (tendsto_const_nhds (x := Real.log b - Real.log a))
  rw [sub_self, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hlogpow (j : ℕ) (hj : 0 < j) : Real.log (Real.log ((x ^ j : ℕ) : ℝ)) =
      Real.log j + Real.log (Real.log x) := by
    rw [Nat.cast_pow, Real.log_pow, Real.log_mul (Nat.cast_ne_zero.mpr hj.ne') hlog.ne']
  rw [Finset.sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.pow_le_pow_right (by omega) hab))]
  simp only [Function.comp_apply, hlogpow a ha, hlogpow b hb, one_div]
  ring

end MathlibExt.NumberTheory.CrootUnitFractions
