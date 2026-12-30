/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Basic

/-!
# Chernoff bounds for indicators under negative cylinder dependence

Let `X i`, for `i` in a finite set `s`, be random variables with values in `{0, 1}`, and suppose
that for every subset `T ⊆ s` the probability that `X i = 1` for all `i ∈ T` is at most
`∏ i ∈ T, p i`. No independence is assumed. Then the moment-generating function of the sum is at
most `∏ i ∈ s, (1 + p i (e ^ t - 1))` at every `t ≥ 0`, and Chernoff's bound turns this into a
tail bound. Independent indicators with `p i = P (X i = 1)` satisfy the condition with equality.

## Implementation notes

On `{0, 1}`, `exp (t X i) = 1 + (e ^ t - 1) X i`, so `exp (t ∑ X i)` is the product
`∏ i ∈ s, (1 + (e ^ t - 1) X i)`, which `Finset.prod_one_add` expands into
`∑ T ⊆ s, (e ^ t - 1) ^ |T| ∏ i ∈ T, X i`. Each product `∏ i ∈ T, X i` is almost everywhere the
indicator of the event that `X i = 1` for all `i ∈ T`, whose probability is at most
`∏ i ∈ T, p i`. The coefficients are nonnegative for `t ≥ 0`, and the bounded sum folds back into
`∏ i ∈ s, (1 + (e ^ t - 1) p i)`. The tail bound is `ProbabilityTheory.measure_ge_le_exp_mul_mgf`.
-/

@[expose] public section

namespace MathlibExt.Probability

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Chernoff bounds under negative cylinder dependence.** Let $P$ be a probability measure and
$s$ a finite index set, and for each $i \in s$ let $X_i$ be a random variable with values in
$\{0, 1\}$ almost surely. Let $p_i$ be real numbers such that, for every subset $T \subseteq s$,
$$P(X_i = 1 \text{ for all } i \in T) \le \prod_{i \in T} p_i.$$
No independence is assumed. Let $S = \sum_{i \in s} X_i$ and $t \ge 0$. Then:

1. $E\bigl[e^{tS}\bigr] \le \prod_{i \in s} \bigl(1 + p_i (e^t - 1)\bigr)$;
2. for every real $a$, $P(S \ge a) \le e^{-ta} \prod_{i \in s} \bigl(1 + p_i (e^t - 1)\bigr)$.

For $T = \emptyset$ the condition reads $1 \le 1$, and for $T = \{i\}$ it gives
$P(X_i = 1) \le p_i$. Independent $X_i$ with $p_i = P(X_i = 1)$ satisfy the condition with
equality, and then the right side of statement 1 is the moment-generating function of $S$.

Source: derived here. Background: A. Panconesi and A. Srinivasan, *Randomized distributed edge
coloring via an extension of the Chernoff–Hoeffding bounds*, SIAM Journal on Computing 26 (1997)
(not read; unverified). -/
theorem mgf_sum_le_prod_of_cylinder_le [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ι → ℝ} (hm : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    (hcyl : ∀ T ⊆ s, P.real {ω | ∀ i ∈ T, X i ω = 1} ≤ ∏ i ∈ T, p i)
    {t : ℝ} (ht : 0 ≤ t) :
    mgf (∑ i ∈ s, X i) P t ≤ ∏ i ∈ s, (1 + p i * (exp t - 1)) ∧
      ∀ a : ℝ, P.real {ω | a ≤ ∑ i ∈ s, X i ω} ≤
        exp (-t * a) * ∏ i ∈ s, (1 + p i * (exp t - 1)) := by
  classical
  set c := exp t - 1 with hc
  have hc0 : 0 ≤ c := sub_nonneg.2 (one_le_exp ht)
  have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, X i ω = 0 ∨ X i ω = 1 := (Filter.eventually_all_finset s).2 h01
  -- On a subset `T`, the product `∏ i ∈ T, X i` is integrable, with mean at most `∏ i ∈ T, p i`.
  have hprod : ∀ T ∈ s.powerset, Integrable (fun ω ↦ ∏ i ∈ T, X i ω) P ∧
      ∫ ω, ∏ i ∈ T, X i ω ∂P ≤ ∏ i ∈ T, p i := by
    intro T hT
    have hT' : T ⊆ s := mem_powerset.1 hT
    have hae : (fun ω ↦ ∏ i ∈ T, X i ω) =ᵐ[P] {ω | ∀ i ∈ T, X i ω = 1}.indicator 1 := by
      filter_upwards [hall] with ω hω
      by_cases h : ∀ i ∈ T, X i ω = 1
      · rw [Set.indicator_of_mem h, prod_eq_one h, Pi.one_apply]
      · obtain ⟨i, hi, hne⟩ := not_forall₂.1 h
        rw [Set.indicator_of_notMem h, prod_eq_zero hi ((hω i (hT' hi)).resolve_right hne)]
    have hnull : NullMeasurableSet {ω | ∀ i ∈ T, X i ω = 1} P := by
      have hset : {ω | ∀ i ∈ T, X i ω = 1} = ⋂ i ∈ T, X i ⁻¹' {1} := by
        ext ω; simp
      rw [hset]
      exact Finset.nullMeasurableSet_biInter T fun i hi =>
        (hm i (hT' hi)).nullMeasurableSet_preimage (measurableSet_singleton 1)
    refine ⟨Integrable.of_bound (Finset.aemeasurable_fun_prod T fun i hi =>
      hm i (hT' hi)).aestronglyMeasurable 1 ?_, ?_⟩
    · filter_upwards [hall] with ω hω
      rw [Real.norm_eq_abs, abs_prod]
      exact prod_le_one₀ (fun i _ => abs_nonneg _) fun i hi => by
        rcases hω i (hT' hi) with h | h <;> simp [h]
    · rw [integral_congr_ae hae, integral_indicator₀ hnull]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      exact hcyl T hT'
  -- The moment-generating function, expanded over the subsets of `s`.
  have hmgf : mgf (∑ i ∈ s, X i) P t ≤ ∏ i ∈ s, (1 + p i * c) := by
    have hpt : (fun ω ↦ exp (t * (∑ i ∈ s, X i) ω)) =ᵐ[P]
        fun ω ↦ ∑ T ∈ s.powerset, c ^ T.card * ∏ i ∈ T, X i ω := by
      filter_upwards [hall] with ω hω
      simp only [Finset.sum_apply]
      rw [mul_sum, exp_sum,
        prod_congr rfl fun i hi => (show exp (t * X i ω) = 1 + c * X i ω by
          rcases hω i hi with h | h <;> simp [h, hc]),
        prod_one_add]
      exact sum_congr rfl fun T _ => by rw [prod_mul_distrib, prod_const]
    have hint : ∀ T ∈ s.powerset, Integrable (fun ω ↦ c ^ T.card * ∏ i ∈ T, X i ω) P :=
      fun T hT => (hprod T hT).1.const_mul _
    rw [mgf, integral_congr_ae hpt, integral_finsetSum _ hint]
    calc ∑ T ∈ s.powerset, ∫ ω, c ^ T.card * ∏ i ∈ T, X i ω ∂P
        ≤ ∑ T ∈ s.powerset, c ^ T.card * ∏ i ∈ T, p i := sum_le_sum fun T hT => by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hprod T hT).2 (pow_nonneg hc0 _)
      _ = ∏ i ∈ s, (1 + p i * c) := by
          rw [prod_one_add]
          exact sum_congr rfl fun T _ => by rw [prod_mul_distrib, prod_const]; ring
  refine ⟨hmgf, fun a => ?_⟩
  -- The sum lies in `[0, |s|]`, so its exponential moments are finite.
  have hexp : Integrable (fun ω ↦ exp (t * (∑ i ∈ s, X i) ω)) P :=
    integrable_exp_mul_of_mem_Icc (a := 0) (b := s.card) (Finset.aemeasurable_sum s hm) (by
      filter_upwards [hall] with ω hω
      simp only [Finset.sum_apply]
      refine ⟨sum_nonneg fun i hi => ?_, ?_⟩
      · rcases hω i hi with h | h <;> simp [h]
      · calc ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, (1 : ℝ) := sum_le_sum fun i hi => by
              rcases hω i hi with h | h <;> simp [h]
          _ = s.card := by simp)
  have hset : {ω | a ≤ ∑ i ∈ s, X i ω} = {ω | a ≤ (∑ i ∈ s, X i) ω} := by
    simp only [Finset.sum_apply]
  rw [hset]
  exact (measure_ge_le_exp_mul_mgf a ht hexp).trans
    (mul_le_mul_of_nonneg_left hmgf (exp_pos _).le)

end MathlibExt.Probability
