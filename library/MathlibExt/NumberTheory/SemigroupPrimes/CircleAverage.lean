/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.Generators
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Continuous tests of the residue coordinate

Fix `t > 0` and let `c` tend to infinity over coprime generators `1 < c < d`.
For the prime averages up to `tcd`, the prime number theorem supplies the zero
frequency and the growing-denominator estimate handles every nonzero frequency.
A uniform Lipschitz bound permits passage to continuous tests on the circle.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes.Generators

open Chebyshev Filter Topology Real Finset MeasureTheory AddCircle

/-- For coprime generators `1 < c < d`, the sum of a continuous complex test on the unit circle at
the residue positions of primes up to `⌊tcd⌋₊`, weighted by `log p` and divided by `tcd`, with
value zero when `t = 0`. -/
def average (t : ℝ) (g : Generators) (f : C(UnitAddCircle, ℂ)) :=
  primeSum (t * g.area) (fun n => f (g.position n)) / ↑(t * g.area)

variable {t : ℝ}

private theorem avg_lipschitz (ht : 0 < t) (g : Generators) :
    LipschitzWith (Real.toNNReal (log 4)) (average t g) := by
  have h : 0 < t * g.area := mul_pos ht g.area_pos
  refine LipschitzWith.of_dist_le_mul fun f k => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (log_nonneg (by norm_num)), average,
    average, ← sub_div, norm_div, Complex.norm_of_nonneg h.le, div_le_iff₀ h, primeSum,
    primeSum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ ⌊t * g.area⌋₊.primesLE, log n * ‖f - k‖ := by
      refine norm_sum_le_of_le _ fun n hn => ?_
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.mem_primesLE.mp hn).2.pos
      rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (log_nonneg hn')]
      exact mul_le_mul_of_nonneg_left ((f - k).norm_coe_le_norm _) (log_nonneg hn')
    _ ≤ _ := by
      rw [← sum_mul, ← theta_eq_sum_primesLE]
      exact (mul_le_mul_of_nonneg_right (theta_le_log4_mul_x h.le) (norm_nonneg _)).trans_eq
        (by ring)

private theorem mean_continuous : Continuous (fun f : C(UnitAddCircle, ℂ) =>
    ∫ x, f x ∂haarAddCircle) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simpa using norm_integral_le_of_norm_le_const (μ := haarAddCircle)
    (ae_of_all _ fun x => (f - g).norm_coe_le_norm x)

private theorem avg_fourier (ht : 0 < t) (h : ℤ) :
    Tendsto (fun g => average t g (fourier h)) large
      (𝓝 (∫ x : UnitAddCircle, fourier h x ∂haarAddCircle)) := by
  by_cases hh : h = 0
  · subst h
    have he (g : Generators) : average t g (fourier 0) = ↑(theta (t * g.area) / (t * g.area)) := by
      simp only [average, primeSum, fourier_zero, mul_one, theta_eq_sum_primesLE,
        Complex.ofReal_div, Complex.ofReal_sum]
    simp only [he, fourier_zero, integral_const, probReal_univ, one_smul]
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp
        (tendsto_theta_div_atTop.comp (tendsto_area.const_mul_atTop ht))
  · have he := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-h)
    simp only [fourierCoeff, neg_neg, smul_eq_mul, mul_one, Pi.single_apply,
      neg_eq_zero, hh, ↓reduceIte] at he
    rw [he]
    exact tendsto_frequency hh ht

private theorem avg_span (ht : 0 < t) (f : C(UnitAddCircle, ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range (@fourier 1))) :
    Tendsto (fun g => average t g f) large (𝓝 (∫ x, f x ∂haarAddCircle)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, rfl⟩ := hf
    exact avg_fourier ht n
  | zero =>
    simpa [average, primeSum] using
      (tendsto_const_nhds (x := (0 : ℂ)) (f := large))
  | add f k _ _ hf hk =>
    simpa only [average, primeSum, ContinuousMap.add_apply, mul_add, sum_add_distrib,
      add_div, integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      using hf.add hk
  | smul a f _ hf =>
    have he (g : Generators) : average t g (a • f) = a * average t g f := by
      simp only [average, primeSum, ContinuousMap.smul_apply, smul_eq_mul, ← mul_div_assoc,
        mul_sum]
      congr 1
      exact sum_congr rfl fun n _ => by ring
    simp only [he, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
    exact hf.const_mul a

/-- For fixed `t > 0` and a continuous test on the unit circle, the sum at the
residue positions of the primes up to `tcd`, with weights `log p / (tcd)`,
tends to the Haar integral as the smaller coprime generator tends to infinity. -/
theorem tendsto_average (ht : 0 < t) (f : C(UnitAddCircle, ℂ)) :
    Tendsto (fun g => average t g f) large (𝓝 (∫ x, f x ∂haarAddCircle)) := by
  have he := (LipschitzWith.uniformEquicontinuous _ _ (avg_lipschitz ht)).equicontinuous
  have hc := he.isClosed_setOfPred_tendsto (l := large) mean_continuous
  have hs := closure_minimal (s := (↑(Submodule.span ℂ (Set.range (@fourier 1))) :
      Set C(UnitAddCircle, ℂ))) (fun k hk => avg_span ht k hk) hc
  apply hs
  rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
  exact Submodule.mem_top

/-- Fix `t > 0` and a continuous real function on the unit circle. For coprime natural generators
`1 < c < d`, the sum of its values at the residue positions of primes up to `tcd`, weighted by
`log p / (tcd)`, tends to its Haar integral as `c` tends to infinity. -/
theorem tendsto_real_average (ht : 0 < t) (f : C(UnitAddCircle, ℝ)) :
    Tendsto (fun g : Generators => (∑ n ∈ ⌊t * g.area⌋₊.primesLE,
      log n * f (g.position n)) / (t * g.area)) large
      (𝓝 (∫ x, f x ∂haarAddCircle)) := by
  let k : C(UnitAddCircle, ℂ) := ⟨fun x => f x, Complex.continuous_ofReal.comp f.continuous⟩
  have he := tendsto_average ht k
  have hh (g : Generators) : average t g k = ↑((∑ n ∈ ⌊t * g.area⌋₊.primesLE,
      log n * f (g.position n)) / (t * g.area)) := by
    simp only [average, primeSum, k, ContinuousMap.coe_mk, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_mul]
  simp only [hh, k, ContinuousMap.coe_mk, integral_complex_ofReal] at he
  simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp he

end MetaMathlibExt.SemigroupPrimes.Generators
