/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Probability.Distributions.PoissonMode

/-!
# Poisson counts from a steady source

`steadySourceCounts rate` is the equal-rate chain of Bateman's equations: its zero-count member is
the exponential decay `exp (-rate * t)`, and each further member is the variation-of-constants
solution, with initial value zero, of the relaxation equation at rate `rate` driven by `rate` times
the previous member.

## Main results

* `steadySourceCounts_eq`: at every real rate and every real time, the `n`-th member of the chain
  is `(rate * t) ^ n / n! * exp (-rate * t)`.
* `steadySourceCounts_unique`: at every real rate, a family of functions that is continuous on
  `[0, ∞)`, satisfies Bateman's equations at positive times and starts from `1, 0, 0, …` agrees
  with the chain on `[0, ∞)`.
* `steadySource_poissonLaw`: for a positive rate, the chain is the unique solution of Bateman's
  equations on `[0, ∞)`, and at each time `t ≥ 0` its members are the masses of the Poisson law of
  mean `rate * t`: total mass one, mean and second centered moment `rate * t`, at positive times
  the modes of that law, and the expected number equal to `n` among `K` independent measurable
  counts with this law on a probability space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace WantedExt.Physics

open MathlibExt.Biology.Dynamics.FeedForwardLoop (relaxation hasDerivAt_relaxation
  relaxation_eq_exp_mul)
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount amount_bolus hasDerivAt_amount)

/-- The equal-rate chain, with unit initial amount in its zero-count member. -/
public noncomputable def steadySourceCounts (rate : ℝ) : ℕ → ℝ → ℝ
  | 0 => amount rate 0 1
  | n + 1 => relaxation rate (fun t => rate * steadySourceCounts rate n t) 0

/-- The zero-count member is the existing zero-input exponential decay. -/
public theorem steadySourceCounts_zero (rate t : ℝ) :
    steadySourceCounts rate 0 t = Real.exp (-rate * t) := by
  simpa [steadySourceCounts] using amount_bolus rate 1 t

/-- **Closed form of the steady-source counts.** Let $\lambda$ be a real rate, and let
$W_0, W_1, \dots$ be the equal-rate chain: $W_0(t) = e^{-\lambda t}$ and, for each natural
number $n$, $W_{n+1}(t) = \int_0^t e^{-\lambda (t - s)} \lambda W_n(s)\,ds$, an oriented integral
when $t < 0$. Then for every natural number $n$ and every real $t$,
$W_n(t) = \frac{(\lambda t)^n}{n!} e^{-\lambda t}$.

Source: derived here. -/
public theorem steadySourceCounts_eq (rate : ℝ) (n : ℕ) (t : ℝ) :
    steadySourceCounts rate n t = (rate * t) ^ n / (n.factorial : ℝ) * Real.exp (-rate * t) := by
  induction n generalizing t with
  | zero => simp [steadySourceCounts_zero]
  | succ n ih =>
    have hint : EqOn (fun s => Real.exp (rate * s) * (rate * steadySourceCounts rate n s))
        (fun s => rate ^ (n + 1) / (n.factorial : ℝ) * s ^ n) (uIcc 0 t) := by
      intro s _
      have he : Real.exp (rate * s) * Real.exp (-rate * s) = 1 := by
        rw [← Real.exp_add]
        simp
      simp only [ih s]
      calc Real.exp (rate * s) * (rate * ((rate * s) ^ n / (n.factorial : ℝ) *
            Real.exp (-rate * s)))
          = rate ^ (n + 1) / (n.factorial : ℝ) * s ^ n *
            (Real.exp (rate * s) * Real.exp (-rate * s)) := by ring
        _ = rate ^ (n + 1) / (n.factorial : ℝ) * s ^ n := by rw [he, mul_one]
    change relaxation rate (fun s => rate * steadySourceCounts rate n s) 0 t = _
    rw [relaxation_eq_exp_mul, intervalIntegral.integral_congr hint,
      intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    ring

private lemma continuous_steadySourceCounts (rate : ℝ) (n : ℕ) :
    Continuous (steadySourceCounts rate n) := by
  rw [show steadySourceCounts rate n = fun t =>
      (rate * t) ^ n / (n.factorial : ℝ) * Real.exp (-rate * t) from
    funext (steadySourceCounts_eq rate n)]
  fun_prop

-- The zero-count member is `amount rate 0 1`, whose derivative `hasDerivAt_amount` gives.
private lemma hasDerivAt_steadySourceCounts_zero (rate t : ℝ) :
    HasDerivAt (steadySourceCounts rate 0) (-rate * steadySourceCounts rate 0 t) t := by
  have h := hasDerivAt_amount rate 0 1 t
  rw [zero_sub, ← neg_mul] at h
  exact h

private lemma hasDerivAt_steadySourceCounts_succ (rate : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (steadySourceCounts rate (n + 1))
      (rate * (steadySourceCounts rate n t - steadySourceCounts rate (n + 1) t)) t := by
  have hc : Continuous fun s => rate * steadySourceCounts rate n s :=
    continuous_const.mul (continuous_steadySourceCounts rate n)
  have h := hasDerivAt_relaxation (α := rate) 0 (fun a b => hc.intervalIntegrable a b)
    hc.continuousAt (t := t)
  change HasDerivAt (relaxation rate (fun s => rate * steadySourceCounts rate n s) 0)
    (rate * (steadySourceCounts rate n t -
      relaxation rate (fun s => rate * steadySourceCounts rate n s) 0 t)) t
  convert h using 1
  ring

/-- **Bateman's equations determine the steady-source counts at nonnegative times.** Let
$\lambda$ be a real rate, and let $W_0, W_1, \dots$ be the equal-rate chain:
$W_0(t) = e^{-\lambda t}$ and, for each natural number $n$,
$W_{n+1}(t) = \int_0^t e^{-\lambda (t - s)} \lambda W_n(s)\,ds$. Let $V_0, V_1, \dots$ be real
functions on $\mathbb{R}$, each continuous on $[0, \infty)$, such that at every $t > 0$ the
function $V_0$ has derivative $-\lambda V_0(t)$ and, for each $n$, the function $V_{n+1}$ has
derivative $\lambda (V_n(t) - V_{n+1}(t))$, and such that $V_0(0) = 1$ and $V_{n+1}(0) = 0$ for
each $n$. Then $V_n(t) = W_n(t)$ for every natural number $n$ and every $t \ge 0$.

Source: derived here. -/
public theorem steadySourceCounts_unique {rate : ℝ} {V : ℕ → ℝ → ℝ}
    (hcont : ∀ n, ContinuousOn (V n) (Ici 0))
    (hderiv₀ : ∀ t, 0 < t → HasDerivAt (V 0) (-rate * V 0 t) t)
    (hderiv : ∀ n t, 0 < t → HasDerivAt (V (n + 1)) (rate * (V n t - V (n + 1) t)) t)
    (hinit₀ : V 0 0 = 1) (hinit : ∀ n, V (n + 1) 0 = 0) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    V n t = steadySourceCounts rate n t := by
  -- A difference whose exponentially weighted form has zero derivative on `(0, ∞)` and vanishes
  -- at `0` vanishes on `[0, ∞)`.
  have key (m : ℕ) (h0 : V m 0 = steadySourceCounts rate m 0)
      (hD : ∀ s, 0 < s → HasDerivAt
        (fun u => Real.exp (rate * u) * (V m u - steadySourceCounts rate m u)) 0 s)
      {t : ℝ} (ht : 0 ≤ t) : V m t = steadySourceCounts rate m t := by
    rcases ht.eq_or_lt with rfl | ht
    · exact h0
    have hc : ContinuousOn
        (fun u => Real.exp (rate * u) * (V m u - steadySourceCounts rate m u)) (Icc 0 t) :=
      (by fun_prop : Continuous fun u => Real.exp (rate * u)).continuousOn.mul
        (((hcont m).mono Icc_subset_Ici_self).sub
          (continuous_steadySourceCounts rate m).continuousOn)
    obtain ⟨c, -, hslope⟩ :=
      exists_hasDerivAt_eq_slope _ (fun _ => (0 : ℝ)) ht hc fun s hs => hD s hs.1
    rw [eq_div_iff (by linarith), zero_mul, h0, sub_self, mul_zero, sub_zero] at hslope
    have hexp := Real.exp_pos (rate * t)
    have := (mul_eq_zero.mp hslope.symm).resolve_left hexp.ne'
    linarith
  induction n generalizing t with
  | zero =>
    refine key 0 (by rw [hinit₀, steadySourceCounts_zero]; simp) (fun s hs => ?_) ht
    convert ((hasDerivAt_id' s).const_mul rate).exp.mul
      ((hderiv₀ s hs).sub (hasDerivAt_steadySourceCounts_zero rate s)) using 1
    simp only [Pi.sub_apply]
    ring
  | succ n ih =>
    refine key (n + 1) (by rw [hinit n, steadySourceCounts_eq]; simp) (fun s hs => ?_) ht
    convert ((hasDerivAt_id' s).const_mul rate).exp.mul
      ((hderiv n s hs).sub (hasDerivAt_steadySourceCounts_succ rate n s)) using 1
    simp only [Pi.sub_apply]
    rw [ih hs.le]
    ring

-- At a mean `r = rate * t`, the chain gives the Poisson masses of mean `r`.
private lemma steadySourceCounts_eq_poissonMeasure_real {rate t : ℝ} {r : NNReal}
    (hr : (r : ℝ) = rate * t) (n : ℕ) :
    steadySourceCounts rate n t = (poissonMeasure r).real {n} := by
  rw [steadySourceCounts_eq, poissonMeasure_real_singleton, hr, neg_mul]
  ring

-- Part 4 uses neither the independence nor the measurability of the counts, nor that `P` is a
-- probability measure: `ProbabilityTheory.integral_sum_ite_eq_of_hasLaw_poissonMeasure` is the
-- general form. The closed form and the uniqueness of part 1 hold at every real rate
-- (`steadySourceCounts_eq`, `steadySourceCounts_unique`).
/-- For a positive constant count rate `rate`, Bateman's equations have a unique solution on
nonnegative times: `W n t = (rate * t) ^ n / n! * exp (-rate * t)`. The functions are continuous at
zero; derivatives are required only at positive times. The recursive construction uses
`relaxation`, with the zero-count case identified by `amount_bolus`.

1. The constructed family solves the equations, and every solution agrees with it on `[0, ∞)`.
2. At each nonnegative time the total mass is one, and the mean and second centered moment
   both equal `rate * t`; all three series converge.
3. At positive mean `μ = rate * t`, adjacent masses have ratio `μ / n`. A noninteger mean has
   the unique mode `⌊μ⌋`; a positive integer mean `m` has exactly the two equal modes `m - 1`
   and `m`, strictly above all other masses.
4. For `K` independent, measurable natural-valued counts with this Poisson law on a probability
   space, the expected number equal to `n` is `K * (rate * t) ^ n / n! * exp (-rate * t)`.
   Measurability and the probability-space condition make the expectation precise.

The model assumes constant source activity and a detector that loses no counts. The historical
scintillation measurements are observations outside these conclusions.

Source: E. Rutherford, H. Geiger and H. Bateman, "The probability variations in the distribution
of α particles", including H. Bateman's appended note "On the probability distribution of
α particles", Philosophical Magazine, Series 6, 20 (1910), 698–707, especially pp. 704–707.
https://doi.org/10.1080/14786441008636955 -/
public theorem steadySource_poissonLaw {rate : ℝ} (hRate : 0 < rate) :
    let W := steadySourceCounts rate
    let IsBatemanSolution : (ℕ → ℝ → ℝ) → Prop := fun V =>
      (∀ n, ContinuousOn (V n) (Ici 0)) ∧
      (∀ t, 0 < t → HasDerivAt (V 0) (-rate * V 0 t) t) ∧
      (∀ n t, 0 < t → HasDerivAt (V (n + 1)) (rate * (V n t - V (n + 1) t)) t) ∧
      V 0 0 = 1 ∧ ∀ n, V (n + 1) 0 = 0
    (IsBatemanSolution W ∧
      (∀ n t, 0 ≤ t → W n t = (rate * t) ^ n / (n.factorial : ℝ) * Real.exp (-rate * t)) ∧
      (∀ V, IsBatemanSolution V → ∀ n t, 0 ≤ t → V n t = W n t)) ∧
    (∀ t, 0 ≤ t →
      HasSum (fun n : ℕ => W n t) 1 ∧
      HasSum (fun n : ℕ => (n : ℝ) * W n t) (rate * t) ∧
      HasSum (fun n : ℕ => ((n : ℝ) - rate * t) ^ 2 * W n t) (rate * t)) ∧
    (∀ t, 0 < rate * t →
      let μ := rate * t
      (∀ n : ℕ, 1 ≤ n → W n t / W (n - 1) t = μ / (n : ℝ)) ∧
      ((¬ ∃ m : ℕ, μ = (m : ℝ)) →
        ∀ n, n ≠ Nat.floor μ → W n t < W (Nat.floor μ) t) ∧
      (∀ m : ℕ, 0 < m → μ = (m : ℝ) →
        W (m - 1) t = W m t ∧
        ∀ n, n ≠ m - 1 → n ≠ m → W n t < W m t)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (K : ℕ) (t : ℝ) (ht : 0 ≤ t) (X : Fin K → Ω → ℕ),
      (∀ i, Measurable (X i)) →
      (∀ i, HasLaw (X i) (poissonMeasure ⟨rate * t, mul_nonneg hRate.le ht⟩) P) →
      iIndepFun X P → ∀ n : ℕ,
        (∫ ω, (∑ i : Fin K, if X i ω = n then (1 : ℝ) else 0) ∂P) =
          (K : ℝ) * ((rate * t) ^ n / (n.factorial : ℝ) * Real.exp (-rate * t))) := by
  dsimp only
  refine ⟨⟨?_, fun n t _ => steadySourceCounts_eq rate n t, ?_⟩, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · refine ⟨fun n => (continuous_steadySourceCounts rate n).continuousOn,
      fun t _ => hasDerivAt_steadySourceCounts_zero rate t,
      fun n t _ => hasDerivAt_steadySourceCounts_succ rate n t, ?_, fun n => ?_⟩
    · simp [steadySourceCounts_zero]
    · simp [steadySourceCounts_eq]
  · intro V hV n t ht
    exact steadySourceCounts_unique hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2 n ht
  · obtain ⟨r, hr⟩ : ∃ r : NNReal, (r : ℝ) = rate * t := ⟨⟨rate * t, mul_nonneg hRate.le ht⟩, rfl⟩
    rw [← hr]
    simp_rw [steadySourceCounts_eq_poissonMeasure_real hr]
    refine ⟨?_, hasSum_natCast_mul_poissonMeasure_real_singleton r,
      hasSum_sq_sub_mul_poissonMeasure_real_singleton r⟩
    simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r
  · refine ⟨fun n hn => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
      rw [Nat.add_sub_cancel, steadySourceCounts_eq, steadySourceCounts_eq, Nat.factorial_succ]
      have hpos : 0 < (rate * t) ^ k / (k.factorial : ℝ) * Real.exp (-rate * t) :=
        mul_pos (div_pos (pow_pos ht k) (by positivity)) (Real.exp_pos _)
      rw [div_eq_div_iff hpos.ne' (by positivity)]
      push_cast
      field_simp
      ring
    · obtain ⟨r, hr⟩ : ∃ r : NNReal, (r : ℝ) = rate * t := ⟨⟨rate * t, ht.le⟩, rfl⟩
      rw [← hr]
      simp_rw [steadySourceCounts_eq_poissonMeasure_real hr]
      exact ⟨fun hnat n hn => poissonMeasure_real_singleton_lt_floor (fun m h => hnat ⟨m, h⟩) hn,
        fun m hm hμ => poissonMeasure_real_singleton_modes_of_eq_natCast hm hμ⟩
  · intro Ω _ P _ K t ht X _ hlaw _ n
    obtain ⟨r, hr, hlaw⟩ : ∃ r : NNReal, (r : ℝ) = rate * t ∧
        ∀ i, HasLaw (X i) (poissonMeasure r) P := ⟨_, rfl, hlaw⟩
    rw [integral_sum_ite_eq_of_hasLaw_poissonMeasure hlaw n, Fintype.card_fin,
      poissonMeasure_real_singleton, hr, neg_mul]
    ring

end WantedExt.Physics
