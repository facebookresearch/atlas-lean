/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathlibExt.Analysis.SpecialFunctions.LogFactorialAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exposure of a canary that a model has not memorized

To test whether a language model has memorized a secret, a canary is placed in its training data and
ranked among $N \ge 1$ candidates by the model; a canary of rank $r$ has exposure
$\log_2 N - \log_2 r$ bits. A canary that the model has not memorized is modelled by a rank uniform
on $1, \dots, N$; then the mean exposure is $\log_2 N - \frac1N \log_2 N!$, between
$(N - 1 - \ln N)/(N \ln 2)$ and $(N - 1)/(N \ln 2) < 1/\ln 2$, and it tends to $1/\ln 2$; the
exposure is at least $k \ge 0$ with probability $\lfloor N / 2^k \rfloor / N \le 2^{-k}$.

* `exposure`: the exposure $\log_2 N - \log_2 r$ of rank $r$ among $N$ candidates.
* `integral_exposure`: for $N \ge 1$ and a rank uniform on $1, \dots, N$, the mean exposure is
  $\log_2 N - \frac1N \log_2 N!$, it lies between $(N - 1 - \ln N)/(N \ln 2)$ and
  $(N - 1)/(N \ln 2)$, and $(N - 1)/(N \ln 2) < 1/\ln 2$.
* `tendsto_mean_exposure`: $\log_2 N - \frac1N \log_2 N!$ tends to $1/\ln 2$ as $N \to \infty$.
* `measureReal_le_exposure`: for $N \ge 1$, a rank uniform on $1, \dots, N$ and a real $k \ge 0$,
  the exposure is at least $k$ with probability $\lfloor N / 2^k \rfloor / N$, which is at most
  $2^{-k}$.

**Reading.** For every $N \ge 1$, a rank uniform on $1, \dots, N$ has mean exposure below $1/\ln 2$,
and an exposure of at least $10$ bits with probability at most $1/1024$; with $N = 4$ candidates,
the exposure is at least $1$ bit with probability $1/2$ (tests).

## References

* N. Carlini, C. Liu, Ú. Erlingsson, J. Kos and D. Song, *The Secret Sharer: Evaluating and Testing
  Unintended Memorization in Neural Networks*, USENIX Security Symposium, 2019.
-/

@[expose] public section

namespace Cslib.MachineLearning.CanaryExposure

open MeasureTheory Finset Filter Topology Real
open MathlibExt.Analysis.SpecialFunctions.LogFactorialAsymptotics
  (tendsto_log_factorial_div_sub_log)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The exposure of rank $r$ among $N$ candidates.** For natural numbers $N$ and $r$, the exposure
is $\log_2 N - \log_2 r$, in bits. Lean's logarithm takes $\log 0 = 0$, so that rank $0$, which no
theorem here uses, has exposure $\log_2 N$.

Source: the exposure of N. Carlini, C. Liu, Ú. Erlingsson, J. Kos and D. Song, *The Secret Sharer:
Evaluating and Testing Unintended Memorization in Neural Networks*, USENIX Security Symposium, 2019,
in substance; written here as notation. -/
noncomputable def exposure (N r : ℕ) : ℝ := logb 2 N - logb 2 r

-- `N log N - N + 1 ≤ log N! ≤ N log N - N + log N + 1` for `N ≥ 1`
private theorem log_factorial_bounds {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * log N - N + 1 ≤ log N.factorial ∧
      log N.factorial ≤ (N : ℝ) * log N - N + log N + 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · have hmono : MonotoneOn log (Set.Icc ((1 : ℕ) : ℝ) (N : ℕ)) :=
      strictMonoOn_log.monotoneOn.mono fun x hx => by
        simp only [Set.mem_Icc, Nat.cast_one] at hx; exact (show (0 : ℝ) < x by linarith)
    have h := hmono.integral_le_sum_Ico hN
    rw [integral_log, Nat.cast_one, log_one, mul_zero, sub_zero] at h
    have hsum : ∑ i ∈ Ico 1 N, log (((i + 1 : ℕ) : ℝ)) = log N.factorial := by
      rw [← sum_log_add_one_eq_log_factorial, range_eq_Ico,
        sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
      simp
    linarith
  · have h := sum_log_le hN1
    rw [Nat.floor_natCast, sum_log_eq_log_factorial] at h
    exact h

-- a uniform rank among `1, …, N` gives every function of the rank the mean of its values
private theorem integral_comp_rank {N : ℕ} (hN : 1 ≤ N) {R : Ω → ℕ} (hR : Measurable R)
    (hunif : ∀ r ∈ Icc 1 N, P.real (R ⁻¹' {r}) = 1 / N) (g : ℕ → ℝ) :
    ∫ ω, g (R ω) ∂P = (∑ r ∈ Icc 1 N, g r) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmass : P.real (R ⁻¹' ↑(Icc 1 N)) = 1 := by
    rw [← sum_measureReal_preimage_singleton _ fun r _ => hR (measurableSet_singleton r),
      sum_congr rfl hunif, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp
  have hae : ∀ᵐ ω ∂P, R ω ∈ Icc 1 N := by
    have h0 : P (R ⁻¹' ↑(Icc 1 N))ᶜ = 0 := by
      rw [← ofReal_measureReal (measure_ne_top _ _), measureReal_compl
        (hR (Finset.measurableSet _)), probReal_univ, hmass, sub_self, ENNReal.ofReal_zero]
    exact measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun ω h => by simpa using h
  have heq : (fun ω => g (R ω)) =ᵐ[P] fun ω =>
      ∑ r ∈ Icc 1 N, g r * (R ⁻¹' {r}).indicator 1 ω := by
    filter_upwards [hae] with ω hω
    rw [sum_eq_single (R ω)]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · intro h; exact absurd hω h
  rw [integral_congr_ae heq, integral_finsetSum _ fun r _ =>
    (Integrable.indicator (f := (1 : Ω → ℝ)) (integrable_const _)
      (hR (measurableSet_singleton r))).const_mul _]
  simp only [integral_const_mul, integral_indicator_one (hR (measurableSet_singleton _))]
  rw [sum_div]
  exact sum_congr rfl fun r hr => by rw [hunif r hr]; ring

/-- **For $N \ge 1$ and a rank uniform on $1, \dots, N$, the mean exposure is
$\log_2 N - \frac1N \log_2 N!$, between $(N - 1 - \ln N)/(N \ln 2)$ and
$(N - 1)/(N \ln 2) < 1/\ln 2$.** On a probability space, let the rank $R$ be measurable with
$P(R = r) = 1/N$ for every $r \in \{1, \dots, N\}$, $N \ge 1$. Then the mean of the exposure of $R$
is $\log_2 N - \frac1N \log_2 N!$; it is at least $(N - 1 - \ln N)/(N \ln 2)$ and at most
$(N - 1)/(N \ln 2)$, and $(N - 1)/(N \ln 2) < 1/\ln 2$.

Source: derived here. -/
theorem integral_exposure {N : ℕ} (hN : 1 ≤ N) {R : Ω → ℕ} (hR : Measurable R)
    (hunif : ∀ r ∈ Icc 1 N, P.real (R ⁻¹' {r}) = 1 / N) :
    ∫ ω, exposure N (R ω) ∂P = logb 2 N - logb 2 N.factorial / N ∧
    (N - 1 - log N) / (N * log 2) ≤ ∫ ω, exposure N (R ω) ∂P ∧
    ∫ ω, exposure N (R ω) ∂P ≤ (N - 1) / (N * log 2) ∧ (N - 1) / (N * log 2) < 1 / log 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hmean : ∫ ω, exposure N (R ω) ∂P = (N * log N - log N.factorial) / (N * log 2) := by
    rw [integral_comp_rank hN hR hunif]
    simp only [exposure, logb, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, ← sum_div]
    have hIcc : Icc 1 N = Ioc 0 N := by ext r; simp only [mem_Icc, mem_Ioc]; omega
    rw [hIcc, sum_log_eq_log_factorial]
    field_simp
  obtain ⟨h1, h2⟩ := log_factorial_bounds hN
  rw [hmean]
  refine ⟨by simp only [logb]; field_simp, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [div_lt_div_iff₀ (by positivity) hl2]
    nlinarith

/-- **The mean exposure $\log_2 N - \frac1N \log_2 N!$ of a uniform rank tends to $1/\ln 2$.** As
$N \to \infty$, $\log_2 N - \frac1N \log_2 N!$ tends to $1/\ln 2$.

Source: derived here, from the first-order asymptotics $\log N! = N \log N - N + o(N)$. -/
theorem tendsto_mean_exposure :
    Tendsto (fun N : ℕ => logb 2 N - logb 2 N.factorial / N) atTop (𝓝 (1 / log 2)) := by
  have h := tendsto_log_factorial_div_sub_log.neg.div_const (log 2)
  have hform : (fun N : ℕ => logb 2 N - logb 2 N.factorial / N) =
      fun N : ℕ => -(log (N.factorial : ℝ) / N - log N) / log 2 := by
    funext N
    simp only [logb]
    ring
  rw [hform]
  simpa using h

/-- **For $N \ge 1$, a rank uniform on $1, \dots, N$ and a real $k \ge 0$, the exposure is at least
$k$ with probability $\lfloor N / 2^k \rfloor / N \le 2^{-k}$.** On a probability space, let the
rank $R$ be measurable with $P(R = r) = 1/N$ for every $r \in \{1, \dots, N\}$, $N \ge 1$, and let
$k \ge 0$ be real. Then the probability that the exposure of $R$ is at least $k$ is
$\lfloor N / 2^k \rfloor / N$, which is at most $2^{-k}$.

Source: derived here. -/
theorem measureReal_le_exposure {N : ℕ} (hN : 1 ≤ N) {R : Ω → ℕ} (hR : Measurable R)
    (hunif : ∀ r ∈ Icc 1 N, P.real (R ⁻¹' {r}) = 1 / N) {k : ℝ} (hk : 0 ≤ k) :
    P.real {ω | k ≤ exposure N (R ω)} = ⌊N / (2 : ℝ) ^ k⌋₊ / N ∧
    P.real {ω | k ≤ exposure N (R ω)} ≤ 2 ^ (-k) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h2k : (1 : ℝ) ≤ 2 ^ k := Real.one_le_rpow one_le_two hk
  have h2k0 : (0 : ℝ) < 2 ^ k := by positivity
  set M := ⌊N / (2 : ℝ) ^ k⌋₊ with hMdef
  have hMN : M ≤ N := Nat.floor_le_of_le (div_le_self hNr.le h2k)
  -- the ranks of exposure at least `k` are `1, …, M`
  have hiff : ∀ r ∈ Icc 1 N, k ≤ exposure N r ↔ r ≤ M := fun r hr => by
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.1 hr).1
    rw [exposure, ← logb_div hNr.ne' hr0.ne', le_logb_iff_rpow_le one_lt_two (by positivity),
      le_div_iff₀ hr0, hMdef, Nat.le_floor_iff (by positivity), le_div_iff₀ h2k0, mul_comm]
  have hset : {ω | k ≤ exposure N (R ω)} = R ⁻¹' {r | k ≤ exposure N r} := rfl
  have hmeas : MeasurableSet (R ⁻¹' {r | k ≤ exposure N r}) :=
    hR (Set.to_countable _).measurableSet
  have hP : P.real {ω | k ≤ exposure N (R ω)} = M / N := by
    rw [hset, ← integral_indicator_one hmeas]
    have h := integral_comp_rank hN hR hunif fun r => if k ≤ exposure N r then (1 : ℝ) else 0
    have hfun : (R ⁻¹' {r | k ≤ exposure N r}).indicator (1 : Ω → ℝ) =
        fun ω => if k ≤ exposure N (R ω) then (1 : ℝ) else 0 := by
      funext ω
      simp [Set.indicator_apply]
    rw [hfun, h, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    have : (Icc 1 N).filter (fun r => k ≤ exposure N r) = Icc 1 M := by
      ext r
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨hr, h'⟩
        exact ⟨hr.1, (hiff r (mem_Icc.2 hr)).1 h'⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans hMN⟩, (hiff r (mem_Icc.2 ⟨h1, h2.trans hMN⟩)).2 h2⟩
    rw [this, Nat.card_Icc, Nat.add_sub_cancel]
  refine ⟨hP, ?_⟩
  rw [hP, Real.rpow_neg zero_le_two, div_le_iff₀ hNr]
  have hfl : (M : ℝ) ≤ N / 2 ^ k := Nat.floor_le (by positivity)
  calc (M : ℝ) ≤ N / 2 ^ k := hfl
    _ = ((2 : ℝ) ^ k)⁻¹ * N := by ring

end Cslib.MachineLearning.CanaryExposure
