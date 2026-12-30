/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.PrimeEstimate

/-!
# Cancellation at a growing denominator

Let the real length `T` and the natural modulus `q` tend to infinity along the
same filter. Suppose eventually `q ≤ exp (3 * log T / 4)` and at each sufficiently
late index there exists a primitive additive character modulo `q` inducing the
phase on all natural numbers. The logarithm-weighted prime sum divided by `T`
then tends to zero. First hold the sieve parameter `K` fixed, then let it grow.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Filter Topology Real Chebyshev

private def residual (K : ℕ) := scale K * ((2 * loss massConstant * mesh K) * exp massConstant) +
  2 * scale K * (mesh K * countConstant)

private theorem residual_limit : Tendsto residual atTop (𝓝 0) := by
  have h : Tendsto (fun K => scale K * mesh K) atTop (𝓝 0) := by
    have ha := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)
    have hb := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)
    simpa only [scale, mesh, mul_assoc, add_mul, one_mul, add_zero, mul_zero] using
      (ha.add hb).const_mul 64
  have he (K) : residual K = scale K * mesh K *
      (2 * loss massConstant * exp massConstant + 2 * countConstant) := by unfold residual; ring
  simp_rw [funext he]
  simpa only [zero_mul] using h.mul_const (2 * loss massConstant * exp massConstant +
    2 * countConstant)

variable {ι : Type*} {l : Filter ι} {T z : ι → ℝ} {q : ι → ℕ}

private theorem primeError_limit (K : ℕ) (hT : Tendsto T l atTop) (hz : Tendsto z l atTop)
    (hq : Tendsto q l atTop) :
    Tendsto (fun i => primeError K (z i) (T i) (q i)) l (𝓝 (residual K)) := by
  have h1 := (tendsto_exp_neg_atTop_nhds_zero.comp hz).const_mul (log 4)
  have h2 := isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero.comp hT
  have h3 := (hz.const_div_atTop (scale K)).add
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hz).const_mul (2 * boxConstant))
  have h4 := tendsto_const_nhds (x := 2 * loss massConstant * mesh K) (f := l)
  have h5 := (((h4.add (tendsto_penalty.comp hq)).mul_const (exp massConstant)).const_mul
    (scale K))
  have h6 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hz
  have h7 := (tendsto_boxLoss hz hq).const_mul
    (4 * (1 / log (1 + mesh K) + 1) * scale K ^ 2)
  have h8 := ((tendsto_const_nhds (x := mesh K * countConstant)).add
    (h6.const_mul (countConstant + 2))).const_mul (2 * scale K)
  simpa only [primeError, residual, Function.comp_def, Pi.sub_apply, id_eq, pow_one,
    mul_zero, add_zero, zero_add] using
    (((h1.add h2).add h3).add (h5.add (h6.const_mul (2 * scale K)))).add (h7.add h8)

/-- Let the real lengths `T` and the natural number moduli `q` tend
to infinity along the same filter. Assume eventually `q ≤ exp (3 log T / 4)`
and that the phase on the naturals is induced by a primitive additive
character modulo `q`. The sum of the phase on primes up to `T`, weighted by
`log p` and divided by `T`, tends to zero. -/
theorem prime_phase {f : ι → ℕ → ℂ} (hT : Tendsto T l atTop) (hq : Tendsto q l atTop)
    (hb : ∀ᶠ i in l, (q i : ℝ) ≤ exp (3 * log (T i) / 4))
    (hf : ∀ᶠ i in l, ∃ χ : AddChar (ZMod (q i)) ℂ,
      χ.IsPrimitive ∧ ∀ n : ℕ, f i n = χ n) :
    Tendsto (fun i => primeSum (T i) (f i) / T i) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := (residual_limit.eventually_lt_const hε).exists
  let z (i) := log (T i) / scale K
  have hz : Tendsto z l atTop :=
    (tendsto_log_atTop.comp hT).atTop_div_const (scale_pos K)
  filter_upwards [hT.eventually (eventually_gt_atTop 0), hq.eventually (eventually_gt_atTop 0),
    hb, hf, hz.eventually (eventually_ge_atTop 32),
    (primeError_limit K hT hz hq).eventually_lt_const hK]
    with i ht hi hb' hf' hz' he
  obtain ⟨χ, hχ, e⟩ := hf'
  have : NeZero (q i) := ⟨hi.ne'⟩
  rw [dist_zero_right, funext e]
  exact (prime_estimate hχ ht hz' (mul_div_cancel₀ _ (scale_pos K).ne').symm hb').trans_lt he

end MetaMathlibExt.SemigroupPrimes
