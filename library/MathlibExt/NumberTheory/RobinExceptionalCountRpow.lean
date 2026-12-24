/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.RobinExceptionalCount
import MathlibExt.Analysis.Asymptotics.MonotoneIntegralCriterion
import MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsup
import MathlibExt.NumberTheory.ElementaryPrimeDensity
import MathlibExt.NumberTheory.PrimeCounting.PrimeLogPartialSummation
import MathlibExt.NumberTheory.PrimeNumberTheorem
import MathlibExt.NumberTheory.SigmaTotientZetaBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.AbelSummation

/-!
# A subpolynomial bound for the number of Robin exceptions

We use the convergence of Newman's theta integral to sharpen the upper estimate in
Mertens' product theorem. Comparing the Euler factors of an exception `n` with those
of the primorial up to `log n` shows that the product of its distinct prime factors
up to `4 log n` accounts for all but `o(log n)` of its logarithm. We count this subset
of primes and the complementary divisor separately.
-/

open Filter Finset Real MeasureTheory Topology

namespace MetaMathlibExt
namespace RobinCount

noncomputable section

private def logDivPrime (p : ℕ) : ℝ := if p.Prime then log p / p else 0

private def S (x : ℝ) : ℝ := ∑ p ∈ Icc 0 ⌊x⌋₊, logDivPrime p

private def logEulerFactor (p : ℕ) : ℝ := -log (1 - (p : ℝ)⁻¹)

private def M (x : ℝ) : ℝ := ∑ p ∈ Nat.primesLE ⌊x⌋₊, logEulerFactor p

private theorem theta_div_tendsto : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one
    (v := fun x : ℝ => x) (u := Chebyshev.theta)
    ((eventually_gt_atTop 0).mono fun _ hx => hx.ne')).mp
    (Asymptotics.isEquivalent_id_of_monotoneOn_of_tendsto_integral_sub_div_sq
      Chebyshev.theta (Chebyshev.theta_mono.monotoneOn _)
      Chebyshev.exists_tendsto_integral_theta_sub_div_sq)

private theorem exists_tendsto_S_sub_log :
    ∃ c : ℝ, Tendsto (fun x => S x - log x) atTop (𝓝 c) := by
  obtain ⟨L, hL⟩ := Chebyshev.exists_tendsto_integral_theta_sub_div_sq
  refine ⟨1 + L, (theta_div_tendsto.add hL).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have ht : IntegrableOn (fun t => Chebyshev.theta t / t ^ 2) (Set.Ioc 1 x) := by
    simp_rw [Chebyshev.theta_eq_sum_Icc, sum_filter, div_eq_inv_mul]
    apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
    apply integrableOn_mul_sum_Icc _ zero_le_one
    refine ContinuousOn.integrableOn_Icc ?_
    exact (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero _ (by
      change t ≠ 0; linarith [ht.1])
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 x) :=
    (continuousOn_id.inv₀ (s := Set.Icc 1 x) (fun t ht =>
      show t ≠ 0 by linarith [ht.1])).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hlog : (∫ t : ℝ in Set.Ioc 1 x, t⁻¹) = log x := by
    rw [← intervalIntegral.integral_of_le hx, integral_inv, div_one]
    simp [Set.uIcc_of_le hx]
  have heq (t : ℝ) : (Chebyshev.theta t - t) / t ^ 2 = Chebyshev.theta t / t ^ 2 - t⁻¹ := by
    by_cases h : t = 0
    · simp [h]
    field_simp
  have hs : S x = Chebyshev.theta x / x + ∫ t in Set.Ioc 1 x, Chebyshev.theta t / t ^ 2 := by
    rw [← Chebyshev.sum_log_div_prime_eq_theta_div_add_integral, Nat.primesLE_eq_filter_Icc_zero,
      sum_filter]
    rfl
  simp_rw [heq]
  rw [integral_sub ht hi, hlog, hs, add_sub_assoc]

-- Compare the Abel sum with the same expression for the minorant `log t + c`.
private theorem abel_lower {y z c : ℝ} (hy : 1 < y) (hyz : y ≤ z)
    (hl : ∀ t ≥ y, log t + c ≤ S t) :
    log (log z) - log (log y) - (log y)⁻¹ * (S y - (log y + c)) ≤
      ∑ p ∈ Ioc ⌊y⌋₊ ⌊z⌋₊, (log p)⁻¹ * logDivPrime p := by
  let f := fun t : ℝ => (log t)⁻¹
  have hy0 : 0 < y := by linarith
  have hd (t : ℝ) (ht : 1 < t) : HasDerivAt f (deriv f t) t := by
    have h := (hasDerivAt_log (by linarith : t ≠ 0)).inv (log_pos ht).ne'
    exact h.deriv.symm ▸ h
  have hc : ContinuousOn (deriv f) (Set.Icc y z) := by
    simp only [f, funext (fun t : ℝ => deriv_inv_log_apply (x := t))]
    refine (continuousOn_id.inv₀ (fun t ht => ?_)).neg.div
      ((continuousOn_id.log (fun t ht => ?_)).pow 2) (fun t ht => ?_)
    · exact (hy0.trans_le ht.1).ne'
    · exact (hy0.trans_le ht.1).ne'
    · exact pow_ne_zero _ (log_pos (hy.trans_le ht.1)).ne'
  have hfi : IntegrableOn (deriv f) (Set.Icc y z) := hc.integrableOn_Icc
  have hs : IntegrableOn (fun t => deriv f t * S t) (Set.Ioc y z) :=
    (integrableOn_mul_sum_Icc logDivPrime hy0.le hfi).mono_set Set.Ioc_subset_Icc_self
  have hg : IntegrableOn (fun t => deriv f t * (log t + c)) (Set.Ioc y z) := by
    refine (hc.mul ((continuousOn_id.log ?_).add continuousOn_const)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
    exact fun _ ht => (hy0.trans_le ht.1).ne'
  have hcomp := setIntegral_mono_on hs hg measurableSet_Ioc fun t ht => by
    apply mul_le_mul_of_nonpos_left (hl t ht.1.le)
    rw [show deriv f t = _ from deriv_inv_log_apply]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr
      (hy0.trans ht.1).le)) (sq_nonneg _)
  have hF : (∫ t in Set.Ioc y z, deriv f t * (log t + c)) =
      (f z * (log z + c) - log (log z)) - (f y * (log y + c) - log (log y)) := by
    rw [← intervalIntegral.integral_of_le hyz]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => f t * (log t + c) - log (log t)) ?_
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hyz).mpr hg)
    intro t ht
    rw [Set.uIcc_of_le hyz] at ht
    have ht1 := hy.trans_le ht.1
    have ht' := hasDerivAt_log (hy0.trans_le ht.1).ne'
    convert ((hd t ht1).mul (ht'.add_const c)).sub (ht'.log (log_pos ht1).ne') using 1
    simp only [f, div_eq_mul_inv]
    ring
  rw [hF] at hcomp
  have hz := mul_le_mul_of_nonneg_left (hl z hyz) (inv_pos.mpr (log_pos (hy.trans_le hyz))).le
  rw [sum_mul_eq_sub_sub_integral_mul logDivPrime (f := f) hy0.le hyz
    (fun t ht => (hd t (hy.trans_le ht.1)).differentiableAt) hfi]
  change _ ≤ f z * S z - f y * S y - ∫ t in Set.Ioc y z, deriv f t * S t
  change f z * _ ≤ f z * _ at hz
  change _ - f y * _ ≤ _
  linarith only [hcomp, hz]

private theorem logEulerFactor_lower {p : ℕ} (hp : p.Prime) : (p : ℝ)⁻¹ ≤ logEulerFactor p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold logEulerFactor
  linarith [log_le_sub_one_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ h))]

private theorem abel_le_increment {y z : ℝ} (hyz : y ≤ z) :
    ∑ p ∈ Ioc ⌊y⌋₊ ⌊z⌋₊, (log p)⁻¹ * logDivPrime p ≤ M z - M y := by
  have hs : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊z⌋₊ := Nat.primesLE_mono (Nat.floor_le_floor hyz)
  have he : Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊ = (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime := by
    ext p
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, mem_filter, mem_Ioc]
    grind
  unfold M
  rw [← eq_sub_of_add_eq (sum_sdiff (f := logEulerFactor) hs), he, sum_filter]
  apply sum_le_sum
  intro p _
  by_cases h : p.Prime
  · rw [ite_eq_left h, logDivPrime, ite_eq_left h, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (log_pos (by exact_mod_cast h.one_lt : (1 : ℝ) < p)).ne', one_mul]
    exact logEulerFactor_lower h
  · simp [logDivPrime, h]

private theorem eventually_log_mertens (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, M y - log (log y) ≤ eulerMascheroniConstant + δ / log y := by
  obtain ⟨c, hc⟩ := exists_tendsto_S_sub_log
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hc.eventually (Metric.ball_mem_nhds c
    (show 0 < δ / 2 by positivity)))
  have hb (t : ℝ) (ht : a ≤ t) : |S t - log t - c| < δ / 2 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using ha t ht
  open MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsupWanted in
  have hm : Tendsto (fun x => M x - log (log x)) atTop (𝓝 eulerMascheroniConstant) :=
    tendsto_sum_log_inv_one_sub_inv_sub_log_log
  filter_upwards [eventually_ge_atTop a, eventually_gt_atTop (1 : ℝ)] with y hya hy
  rw [← sub_le_iff_le_add]
  apply ge_of_tendsto hm
  filter_upwards [eventually_ge_atTop y] with z hz
  have hl (t : ℝ) (ht : y ≤ t) : log t + (c - δ / 2) ≤ S t := by
    linarith [(abs_lt.mp (hb t (hya.trans ht))).1]
  have hh := (abel_lower hy hz hl).trans (abel_le_increment hz)
  have he : S y - (log y + (c - δ / 2)) ≤ δ := by linarith [(abs_lt.mp (hb y hya)).2]
  rw [div_eq_inv_mul]
  linarith only [hh, mul_le_mul_of_nonneg_left he (inv_pos.mpr (log_pos hy)).le]

-- An exception has at least the indicated logarithmic Euler sum by σ(n)φ(n) < n².
private theorem robin_le_sum {n : ℕ} (hn : 1 < n) (hy : 1 < log n)
    (hr : exp eulerMascheroniConstant * n * log (log n) ≤ (ArithmeticFunction.sigma 1 n : ℝ)) :
    eulerMascheroniConstant + log (log (log n)) ≤ ∑ p ∈ n.primeFactors, logEulerFactor p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  have ht : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n)
  have hb := (div_lt_iff₀ (sq_pos_of_pos hn0)).mp (Nat.sigma_mul_totient_ratio_bounds hn).2
  have hi : exp eulerMascheroniConstant * log (log n) ≤ (n : ℝ) / n.totient := by
    rw [le_div_iff₀ ht, ← mul_le_mul_iff_right₀ hn0]
    nlinarith only [hb, mul_le_mul_of_nonneg_right hr ht.le]
  have he : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  have hh := log_le_log (mul_pos (exp_pos _) (log_pos hy)) hi
  rw [log_mul (exp_pos _).ne' (log_pos hy).ne', log_exp, log_div hn0.ne' ht.ne', he,
    log_mul hn0.ne' (right_ne_zero_of_mul (he ▸ ht.ne')), log_prod] at hh
  · simp only [logEulerFactor, sum_neg_distrib]
    linarith
  · intro p hp
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt))).ne'

private theorem logEulerFactor_upper {p : ℕ} (hp : p.Prime) :
    logEulerFactor p ≤ 1 / (p - 1 : ℝ) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0 : ℝ) < p := by linarith
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  have h2 := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  unfold logEulerFactor
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr h2)).trans_eq ?_
  field_simp
  ring

-- Charge a prime `p` the cost `log p`, with half price for `p > 4y`.
-- The primes up to `y` maximise the resulting surplus up to a small relative error.
private theorem weighted_sum_le {y δ : ℝ} (hy : 1 < y) (hδ : 0 < δ)
    (hlarge : 1 ≤ δ * (y - 1)) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    y * log y * (∑ p ∈ s, logEulerFactor p) ≤
      y * log y * M y - Chebyshev.theta y +
      (1 / 2 + δ) * (∑ p ∈ s, log p) +
      (1 / 2) * ∑ p ∈ s.filter (fun p : ℕ => (p : ℝ) ≤ 4 * y), log p := by
  let P := Nat.primesLE ⌊y⌋₊
  let w (p : ℕ) := y * log y * logEulerFactor p - log p
  have hy0 : 0 < y := by linarith
  have hl := log_pos hy
  have hlow : ∑ p ∈ s ∩ P, w p ≤ ∑ p ∈ P, w p := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intro p hp _
    obtain ⟨hp', hpr⟩ := Nat.mem_primesLE.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hpy := (Nat.le_floor_iff hy0.le).mp hp'
    apply sub_nonneg.mpr
    calc
      log p ≤ log y := log_le_log hp0 hpy
      _ ≤ y * log y * (p : ℝ)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hp0]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (logEulerFactor_lower hpr) (by positivity)
  let b (p : ℕ) := (1 / 2 + δ) * log p + (if (p : ℝ) ≤ 4 * y then (1 / 2) * log p else 0)
  have hb : ∑ p ∈ s, (y * log y * logEulerFactor p - b p) ≤ ∑ p ∈ s ∩ P, w p := by
    rw [← sum_sdiff (inter_subset_left (s₁ := s) (s₂ := P))]
    apply add_le_of_nonpos_of_le
    · apply sum_nonpos
      intro p hp
      obtain ⟨hps, hpn⟩ := mem_sdiff.mp hp
      have hpr := hs p hps
      have hpy : y < (p : ℝ) := lt_of_not_ge fun h => hpn (mem_inter.mpr
        ⟨hps, Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hpr⟩⟩)
      have hp1 : 0 < (p : ℝ) - 1 := by linarith
      have hlog := log_le_log hy0 hpy.le
      apply sub_nonpos.mpr
      refine (mul_le_mul_of_nonneg_left (logEulerFactor_upper hpr)
        (mul_pos hy0 hl).le).trans ?_
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hp1]
      unfold b
      split_ifs with h
      · have he : y ≤ (1 + δ) * (p - 1 : ℝ) := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_right he hl.le,
          mul_le_mul_of_nonneg_right hlog (show 0 ≤ (1 + δ) * (p - 1 : ℝ) by positivity)]
      · have he : y ≤ (1 / 2 + δ) * (p - 1 : ℝ) := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_right he hl.le,
          mul_le_mul_of_nonneg_right hlog (show 0 ≤ (1 / 2 + δ) * (p - 1 : ℝ) by positivity)]
    · apply sum_le_sum
      intro p hp
      have hp' := Nat.mem_primesLE.mp (mem_inter.mp hp).2
      have hp4 : (p : ℝ) ≤ 4 * y := ((Nat.le_floor_iff hy0.le).mp hp'.1).trans (by linarith)
      have hlog : 0 ≤ log p := log_nonneg (by exact_mod_cast hp'.2.one_le)
      simp only [b, ite_eq_left hp4, w]
      nlinarith
  have h := hb.trans hlow
  simp only [b, w, sum_sub_distrib, sum_add_distrib, ← sum_filter, ← mul_sum] at h
  rw [Chebyshev.theta_eq_sum_primesLE]
  unfold M
  dsimp only [P] at h
  linarith only [h]

private theorem log_prime_prod {n : ℕ} {s : Finset ℕ} (h : s ⊆ n.primeFactors) :
    log (∏ p ∈ s, p : ℕ) = ∑ p ∈ s, log p := by
  rw [Nat.cast_prod, log_prod]
  exact fun _ hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (h hp)).ne_zero

-- The three losses come from Mertens' estimate, the estimate for θ and the
-- coefficient of the sum over all prime factors in `weighted_sum_le`.
private theorem eventually_large_divisor {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      exp eulerMascheroniConstant * n * log (log n) ≤ (ArithmeticFunction.sigma 1 n : ℝ) →
      ∃ s : Finset ℕ, s ⊆ Nat.primesLE ⌊4 * log n⌋₊ ∧
        ∃ q : ℕ, (q : ℝ) ≤ (n : ℝ) ^ η ∧ n = q * ∏ p ∈ s, p := by
  let δ := η / 6
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, ht.eventually_gt_atTop 1,
    ht.eventually_ge_atTop (1 / δ + 1), ht.eventually (eventually_log_mertens δ hδ),
    ht.eventually (theta_div_tendsto.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith)))]
    with n hn hy hlarge hm htheta
  intro hr
  let y := log n
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlog := log_pos hy
  have hn0 : 0 < n := by omega
  have hl : 1 ≤ δ * (y - 1) := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact le_sub_iff_add_le.mpr hlarge
  let s := n.primeFactors.filter fun p : ℕ => (p : ℝ) ≤ 4 * y
  have hs : s ⊆ n.primeFactors := filter_subset _ _
  let d := ∏ p ∈ s, p
  have hd : d ∣ n := dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd n)
  obtain ⟨q, hq⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ hn0
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos ⟨d, hq.trans (mul_comm _ _)⟩ hn0
  refine ⟨s, ?_, q, ?_, hq.trans (mul_comm _ _)⟩
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (mem_filter.mp hp).2,
      Nat.prime_of_mem_primeFactors (hs hp)⟩
  have hall : ∑ p ∈ n.primeFactors, log p ≤ y := by
    rw [← log_prime_prod (n := n) Subset.rfl]
    exact log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd n) hn0)
      (by exact_mod_cast Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n))
  have hw := weighted_sum_le hy hδ hl n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have hsum := mul_le_mul_of_nonneg_left (robin_le_sum hn hy hr) (mul_pos hy0 hlog).le
  have hprod : y * log y * (M y - log (log y) - eulerMascheroniConstant) ≤ y * δ := by
    have h := (le_div_iff₀ hlog).mp (sub_le_iff_le_add'.mpr hm)
    linarith only [mul_le_mul_of_nonneg_left h hy0.le]
  have hth : (1 - δ) * y < Chebyshev.theta y := (lt_div_iff₀ hy0).mp htheta
  have hsmall : y - (∑ p ∈ s, log p) ≤ η * y := by
    have hηδ : η = 6 * δ := by unfold δ; ring
    rw [hηδ]
    change y * log y * _ ≤ y * log y * M y - Chebyshev.theta y + _ +
      (1 / 2) * ∑ p ∈ s, log p at hw
    change y * log y * (eulerMascheroniConstant + log (log y)) ≤ _ at hsum
    linarith only [hw, hsum, hprod, hth,
      mul_le_mul_of_nonneg_left hall (show 0 ≤ 1 / 2 + δ by positivity)]
  have hyq : y = log (d : ℝ) + log (q : ℝ) := by
    change log (n : ℝ) = _
    rw [hq, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  rw [← log_prime_prod hs] at hsmall
  rw [← log_le_log_iff (by positivity) (by positivity), log_rpow (by positivity)]
  change log (q : ℝ) ≤ η * y
  change y - log (d : ℝ) ≤ _ at hsmall
  linarith only [hyq, hsmall]

private theorem eventually_few_subsets {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (2 : ℝ) ^ (Nat.primeCounting ⌊4 * log x⌋₊) ≤ x ^ η := by
  have ht : Tendsto (fun x : ℝ => ⌊4 * log x⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  filter_upwards [eventually_gt_atTop 1, ht.eventually_gt_atTop 0,
    ht.eventually (tendsto_primeCounting_div_elementary.eventually
      (gt_mem_nhds (by positivity : 0 < η / 4)))] with x hx hn hb
  have hx0 := zero_lt_one.trans hx
  have hb' := (div_lt_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < _)).mp hb
  have hh := Nat.floor_le (mul_pos (by norm_num : (0 : ℝ) < 4) (log_pos hx)).le
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow hx0]
  apply le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [log_two_lt_d9]))
  linarith only [hb', mul_le_mul_of_nonneg_left hh hη.le]

end
end RobinCount

open RobinCount

/-- **Failures of Robin's inequality number $O(x^\varepsilon)$.** Let $N_R(x)$ be the number of
elements of the Robin exceptional set up to $x$. For every real $\varepsilon > 0$,
$N_R(x) = O(x^\varepsilon)$ as the real number $x$ tends to infinity.

Source: Florian Luca and Patrick Solé, *On Robin's Inequality*, INTEGERS 25 (2025), Article A8,
Theorem 3 (`integers-2025-A8-thm-3`). -/
public theorem card_robinExceptionalSet_isBigO_rpow (ε : ℝ) (hε : 0 < ε) :
    (fun x : ℝ => ((robinExceptionalSet x).card : ℝ)) =O[atTop] fun x : ℝ => x ^ ε := by
  let η := ε / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_large_divisor hη)
  refine Asymptotics.IsBigO.of_bound (N + 2 : ℝ) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_few_subsets hη] with x hx hsub
  have hx0 := zero_lt_one.trans_le hx
  let P := Nat.primesLE ⌊4 * log x⌋₊
  let Q := range (⌊x ^ η⌋₊ + 1)
  let f : Finset ℕ × ℕ → ℕ := fun a => a.2 * ∏ p ∈ a.1, p
  have hcover : robinExceptionalSet x ⊆ range N ∪ (P.powerset ×ˢ Q).image f := by
    intro n hn
    obtain ⟨hnx, hr⟩ := mem_filter.mp hn
    obtain ⟨hn0, hle⟩ := mem_Ioc.mp hnx
    have hnx' := (Nat.le_floor_iff hx0.le).mp hle
    rcases lt_or_ge n N with h | h
    · exact mem_union_left _ (mem_range.mpr h)
    obtain ⟨s, hs, q, hq, he⟩ := hN n h hr
    refine mem_union_right _ (mem_image.mpr ⟨(s, q), mem_product.mpr ⟨mem_powerset.mpr ?_,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))⟩, he.symm⟩)
    · exact hs.trans (Nat.primesLE_mono (Nat.floor_le_floor
        (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hnx') (by norm_num))))
    · exact hq.trans (rpow_le_rpow (Nat.cast_nonneg _) hnx' hη.le)
  have hc := (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  simp only [card_range, card_product, card_powerset, P, Q,
    Nat.primesLE_card_eq_primeCounting] at hc
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hc'
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (rpow_nonneg hx0.le _)]
  have hm : (1 : ℝ) ≤ x ^ η := one_le_rpow hx hη.le
  have hq : (⌊x ^ η⌋₊ : ℝ) + 1 ≤ 2 * x ^ η := by linarith [Nat.floor_le (rpow_nonneg hx0.le η)]
  have he : x ^ η * x ^ η = x ^ ε := by rw [← rpow_add hx0, show η + η = ε by unfold η; ring]
  refine hc'.trans ?_
  have hb := mul_le_mul hsub hq (by positivity) (by positivity)
  linarith only [hb, he, mul_le_mul_of_nonneg_left (one_le_rpow hx hε.le) (Nat.cast_nonneg N)]

end MetaMathlibExt
