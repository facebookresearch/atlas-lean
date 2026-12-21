/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.SubGaussian

/-!
# The maximum of finitely many sub-Gaussian variables

Let `ι` be a finite nonempty index type with `N` elements and `X i`, for `i : ι`, real random
variables on a probability space, each with a sub-Gaussian moment-generating function of
parameter `c` (`ProbabilityTheory.HasSubgaussianMGF (X i) c μ`: `E[exp (t X i)] ≤ exp (c t² / 2)`
for every real `t`). No independence is assumed. Then:

* `integral_iSup_le`: `E[max_i X i] ≤ √(2 c log N)`;
* `measureReal_le_iSup_le`: `P(max_i X i ≥ u) ≤ N exp (-u² / (2 c))` for `u ≥ 0`, and
  `P(max_i X i ≥ √(2 c log N) + t) ≤ exp (-t² / (2 c))` for `t ≥ 0`;
* `integral_iSup_abs_le`: `E[max_i |X i|] ≤ √(2 c log (2 N))`.

## Implementation notes

The maximum is `⨆ i, X i ω`, the supremum of finitely many reals, which is attained. The divisions
by `2 c` follow Lean's convention `x / 0 = 0`: for `c = 0` the tail bounds read `N` and `1`.

The expectation bound comes from `λ E[max_i X i] ≤ log E[∑ i, exp (λ X i)] ≤ log N + c λ² / 2` for
every `λ > 0`. The first inequality is proved pointwise, from `log y ≤ log s + y / s - 1` with `s`
the mean of `∑ i, exp (λ X i)`, so no Jensen inequality for integrals is needed. The best `λ` is
`√(2 log N / c)` when `c > 0` and `N ≥ 2`; otherwise the bound for every `λ` gives
`E[max_i X i] ≤ 0`. The bound for `max_i |X i|` applies the first one to the `2 N` variables
`X i` and `-X i`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013 (not read; unverified), as background
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace MathlibExt.Probability.SubgaussianMaximum

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {c : ℝ≥0}

omit [Fintype ι] [Nonempty ι] in
private lemma le_iSup_of_finite [Finite ι] (v : ι → ℝ) (i : ι) : v i ≤ ⨆ j, v j :=
  le_ciSup (Set.finite_range _).bddAbove i

omit [IsProbabilityMeasure μ] [Fintype ι] in
private lemma integrable_iSup [Finite ι] (hX : ∀ i, HasSubgaussianMGF (X i) c μ) :
    Integrable (fun ω ↦ ⨆ i, X i ω) μ := by
  have := Fintype.ofFinite ι
  refine (integrable_finsetSum Finset.univ (fun i _ ↦ (hX i).integrable.norm)).mono'
    (AEMeasurable.iSup (fun i ↦ (hX i).aemeasurable)).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω ↦ ?_
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ X i ω)
  change ‖⨆ i, X i ω‖ ≤ ∑ i, ‖X i ω‖
  rw [← hi]
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (X j ω)) (Finset.mem_univ i)

-- For every real `λ`, `λ E[max_i X i] ≤ log N + c λ² / 2`.
private lemma mul_integral_iSup_le (hX : ∀ i, HasSubgaussianMGF (X i) c μ) (l : ℝ) :
    l * ∫ ω, ⨆ i, X i ω ∂μ ≤ log (Fintype.card ι) + c * l ^ 2 / 2 := by
  set Z : Ω → ℝ := fun ω ↦ ∑ i, exp (l * X i ω) with hZ
  have hZint : Integrable Z μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_exp_mul l
  set s := ∫ ω, Z ω ∂μ with hs
  have hs_eq : s = ∑ i, mgf (X i) μ l := by
    rw [hs, hZ, integral_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_exp_mul l]
    rfl
  have hs_pos : 0 < s := by
    rw [hs_eq]
    exact Finset.sum_pos (fun i _ ↦ mgf_pos ((hX i).integrable_exp_mul l)) Finset.univ_nonempty
  have hs_le : s ≤ Fintype.card ι * exp (c * l ^ 2 / 2) := by
    rw [hs_eq]
    calc ∑ i, mgf (X i) μ l ≤ ∑ _i : ι, exp (c * l ^ 2 / 2) :=
          Finset.sum_le_sum fun i _ ↦ (hX i).mgf_le l
      _ = Fintype.card ι * exp (c * l ^ 2 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Pointwise: `λ max_i X i ≤ log Z ≤ log s + Z / s - 1`.
  have hpt : ∀ ω, l * ⨆ i, X i ω ≤ log s + Z ω / s - 1 := by
    intro ω
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ X i ω)
    have hZpos : 0 < Z ω := Finset.sum_pos (fun i _ ↦ exp_pos _) Finset.univ_nonempty
    have h1 : l * ⨆ i, X i ω ≤ log (Z ω) := by
      rw [← hj, ← log_exp (l * X j ω)]
      exact log_le_log (exp_pos _)
        (Finset.single_le_sum (f := fun i ↦ exp (l * X i ω)) (fun i _ ↦ (exp_pos _).le)
          (Finset.mem_univ j))
    have h2 : log (Z ω / s) ≤ Z ω / s - 1 := log_le_sub_one_of_pos (div_pos hZpos hs_pos)
    rw [log_div hZpos.ne' hs_pos.ne'] at h2
    linarith
  have h1 : Integrable (fun ω ↦ log s + Z ω / s) μ := (integrable_const _).add (hZint.div_const s)
  have h2 : Integrable (fun ω ↦ log s + Z ω / s - 1) μ := h1.sub (integrable_const _)
  have hval : ∫ ω, (log s + Z ω / s - 1) ∂μ = log s := by
    rw [integral_sub h1 (integrable_const _), integral_add (integrable_const _) (hZint.div_const s),
      integral_div, ← hs, div_self hs_pos.ne']
    simp
  have hint : l * ∫ ω, ⨆ i, X i ω ∂μ ≤ log s := by
    rw [← integral_const_mul, ← hval]
    exact integral_mono ((integrable_iSup hX).const_mul l) h2 hpt
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  calc l * ∫ ω, ⨆ i, X i ω ∂μ ≤ log s := hint
    _ ≤ log (Fintype.card ι * exp (c * l ^ 2 / 2)) := log_le_log hs_pos hs_le
    _ = log (Fintype.card ι) + c * l ^ 2 / 2 := by
        rw [log_mul hN.ne' (exp_pos _).ne', log_exp]

/-- **Expected maximum of sub-Gaussian variables.** Let $\iota$ be a finite nonempty set with
$N$ elements and $(X_i)_{i \in \iota}$ real random variables on a probability space, not
necessarily independent. Let $c \ge 0$ and suppose that every $X_i$ has a sub-Gaussian
moment-generating function with parameter $c$: $\mathbb E[e^{t X_i}] \le e^{c t^2 / 2}$ for every
real $t$. Then
$$\mathbb E\Bigl[\max_{i \in \iota} X_i\Bigr] \le \sqrt{2 c \log N},$$
where $\log$ is the natural logarithm.

Source: derived here. Background: S. Boucheron, G. Lugosi and P. Massart, *Concentration
Inequalities*, Oxford University Press, 2013 (not read; unverified). -/
theorem integral_iSup_le (hX : ∀ i, HasSubgaussianMGF (X i) c μ) :
    ∫ ω, ⨆ i, X i ω ∂μ ≤ √(2 * c * log (Fintype.card ι)) := by
  set m := ∫ ω, ⨆ i, X i ω ∂μ with hm
  set a := log (Fintype.card ι) with ha
  have ha0 : 0 ≤ a := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hc0 : (0 : ℝ) ≤ c := c.2
  have hbound : ∀ l : ℝ, 0 < l → l * m ≤ a + c * l ^ 2 / 2 := fun l _ ↦
    mul_integral_iSup_le hX l
  rcases hc0.lt_or_eq with hc | hc
  · rcases ha0.lt_or_eq with hapos | ha0'
    · -- `c > 0` and `N ≥ 2`: take `λ = √(2 a / c)`.
      set l := √(2 * a / c) with hl
      have hlpos : 0 < l := sqrt_pos.2 (by positivity)
      have hl2 : l ^ 2 = 2 * a / c := sq_sqrt (by positivity)
      have h := hbound l hlpos
      rw [hl2, mul_div_assoc', mul_div_cancel_left₀ _ hc.ne'] at h
      have hprod : √(2 * c * a) * l = 2 * a := by
        rw [hl, ← sqrt_mul (by positivity), show 2 * c * a * (2 * a / c) = (2 * a) ^ 2 by
          field_simp, sqrt_sq (by positivity)]
      have : m * l ≤ √(2 * c * a) * l := by rw [hprod, mul_comm]; linarith
      exact le_of_mul_le_mul_right this hlpos
    · -- `N = 1`: the bound for every `λ` gives `E[max] ≤ 0`.
      rw [← ha0', mul_zero, sqrt_zero]
      refine le_of_not_gt fun hpos ↦ ?_
      have h := hbound (m / c) (div_pos hpos hc)
      rw [← ha0', zero_add] at h
      have : m / c * m ≤ m / c * (m / 2) := by
        calc m / c * m ≤ c * (m / c) ^ 2 / 2 := h
          _ = m / c * (m / 2) := by field_simp
      have := le_of_mul_le_mul_left this (div_pos hpos hc)
      linarith
  · -- `c = 0`: the bound for every `λ` gives `E[max] ≤ 0`.
    rw [← hc, mul_zero, zero_mul, sqrt_zero]
    refine le_of_not_gt fun hpos ↦ ?_
    have h := hbound ((a + 1) / m) (div_pos (by linarith) hpos)
    rw [← hc, zero_mul, zero_div, add_zero, div_mul_cancel₀ _ hpos.ne'] at h
    linarith

/-- **Tail of the maximum of sub-Gaussian variables.** Let $\iota$ be a finite nonempty set with
$N$ elements and $(X_i)_{i \in \iota}$ real random variables on a probability space, not
necessarily independent, each with a sub-Gaussian moment-generating function with parameter
$c \ge 0$: $\mathbb E[e^{t X_i}] \le e^{c t^2 / 2}$ for every real $t$. Then for every $u \ge 0$,
$$\mathbb P\Bigl(\max_{i \in \iota} X_i \ge u\Bigr) \le N e^{-u^2 / (2 c)},$$
and for every $t \ge 0$,
$$\mathbb P\Bigl(\max_{i \in \iota} X_i \ge \sqrt{2 c \log N} + t\Bigr) \le e^{-t^2 / (2 c)}.$$
Here $\log$ is the natural logarithm, and for $c = 0$ both exponents are read as $0$ by the
convention $x / 0 = 0$.

Source: derived here. -/
theorem measureReal_le_iSup_le (hX : ∀ i, HasSubgaussianMGF (X i) c μ) :
    (∀ u : ℝ, 0 ≤ u →
      μ.real {ω | u ≤ ⨆ i, X i ω} ≤ Fintype.card ι * exp (-u ^ 2 / (2 * c))) ∧
    (∀ t : ℝ, 0 ≤ t →
      μ.real {ω | √(2 * c * log (Fintype.card ι)) + t ≤ ⨆ i, X i ω} ≤
        exp (-t ^ 2 / (2 * c))) := by
  have hunion : ∀ u : ℝ, 0 ≤ u →
      μ.real {ω | u ≤ ⨆ i, X i ω} ≤ Fintype.card ι * exp (-u ^ 2 / (2 * c)) := by
    intro u hu
    have hsub : {ω | u ≤ ⨆ i, X i ω} ⊆ ⋃ i, {ω | u ≤ X i ω} := by
      intro ω hω
      obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ X i ω)
      exact Set.mem_iUnion.2 ⟨j, by simpa [← hj] using hω⟩
    calc μ.real {ω | u ≤ ⨆ i, X i ω} ≤ μ.real (⋃ i, {ω | u ≤ X i ω}) := measureReal_mono hsub
      _ ≤ ∑ i, μ.real {ω | u ≤ X i ω} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : ι, exp (-u ^ 2 / (2 * c)) :=
          Finset.sum_le_sum fun i _ ↦ (hX i).measure_ge_le hu
      _ = Fintype.card ι * exp (-u ^ 2 / (2 * c)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨hunion, fun t ht ↦ ?_⟩
  have hc0 : (0 : ℝ) ≤ c := c.2
  rcases hc0.lt_or_eq with hc | hc
  · set a := √(2 * c * log (Fintype.card ι)) with ha
    have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hlogN : 0 ≤ log (Fintype.card ι) := log_nonneg (by exact_mod_cast Fintype.card_pos)
    have ha0 : 0 ≤ a := sqrt_nonneg _
    have ha2 : a ^ 2 = 2 * c * log (Fintype.card ι) := sq_sqrt (by positivity)
    have h := hunion (a + t) (by linarith)
    refine h.trans ?_
    have hexp : exp (-(a + t) ^ 2 / (2 * c)) ≤
        exp (-log (Fintype.card ι)) * exp (-t ^ 2 / (2 * c)) := by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have hsq : a ^ 2 + t ^ 2 ≤ (a + t) ^ 2 := by nlinarith
      have hlogeq : log (Fintype.card ι) = a ^ 2 / (2 * c) := by
        rw [ha2]; field_simp
      calc -(a + t) ^ 2 / (2 * c) ≤ (-(a ^ 2) - t ^ 2) / (2 * c) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = -log (Fintype.card ι) + -t ^ 2 / (2 * c) := by rw [hlogeq]; ring
    calc (Fintype.card ι : ℝ) * exp (-(a + t) ^ 2 / (2 * c))
        ≤ Fintype.card ι * (exp (-log (Fintype.card ι)) * exp (-t ^ 2 / (2 * c))) :=
          mul_le_mul_of_nonneg_left hexp hN.le
      _ = exp (-t ^ 2 / (2 * c)) := by
          rw [exp_neg, exp_log hN, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  · rw [← hc, mul_zero, div_zero, exp_zero]
    exact measureReal_le_one

/-- **Expected maximum of the absolute values of sub-Gaussian variables.** Let $\iota$ be a
finite nonempty set with $N$ elements and $(X_i)_{i \in \iota}$ real random variables on a
probability space, not necessarily independent, each with a sub-Gaussian moment-generating
function with parameter $c \ge 0$: $\mathbb E[e^{t X_i}] \le e^{c t^2 / 2}$ for every real $t$.
Then
$$\mathbb E\Bigl[\max_{i \in \iota} |X_i|\Bigr] \le \sqrt{2 c \log (2 N)},$$
where $\log$ is the natural logarithm.

Source: derived here. -/
theorem integral_iSup_abs_le (hX : ∀ i, HasSubgaussianMGF (X i) c μ) :
    ∫ ω, ⨆ i, |X i ω| ∂μ ≤ √(2 * c * log (2 * Fintype.card ι)) := by
  -- The `2 N` variables `X i` and `-X i`.
  set Y : ι × Bool → Ω → ℝ := fun p ↦ if p.2 then X p.1 else -X p.1 with hY
  have hYsub : ∀ p, HasSubgaussianMGF (Y p) c μ := by
    rintro ⟨i, b⟩
    cases b
    · exact (hX i).neg
    · exact hX i
  have h := integral_iSup_le hYsub
  have hcard : (Fintype.card (ι × Bool) : ℝ) = 2 * Fintype.card ι := by
    rw [Fintype.card_prod, Fintype.card_bool]; push_cast; ring
  rw [hcard] at h
  have heq : ∀ ω, ⨆ p, Y p ω = ⨆ i, |X i ω| := by
    intro ω
    refine le_antisymm (ciSup_le fun p ↦ ?_) (ciSup_le fun i ↦ ?_)
    · obtain ⟨i, b⟩ := p
      refine le_trans ?_ (le_iSup_of_finite (fun i ↦ |X i ω|) i)
      cases b
      · simpa [hY] using neg_le_abs (X i ω)
      · simpa [hY] using le_abs_self (X i ω)
    · rcases le_total 0 (X i ω) with h0 | h0
      · rw [abs_of_nonneg h0]
        simpa [hY] using le_iSup_of_finite (fun p ↦ Y p ω) (i, true)
      · rw [abs_of_nonpos h0]
        simpa [hY] using le_iSup_of_finite (fun p ↦ Y p ω) (i, false)
  simpa only [heq] using h

end MathlibExt.Probability.SubgaussianMaximum
