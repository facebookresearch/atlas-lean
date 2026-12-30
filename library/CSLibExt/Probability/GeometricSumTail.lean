/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import CSLibExt.Bioinformatics.Alignment.ScoreSignificance.GumbelTail

/-!
# Tail bounds for sums of geometric and exponential variables

Let `X₁, …, Xₙ` be independent real random variables whose moment generating functions are
dominated by those of exponential laws: `E[exp (t Xᵢ)] ≤ (1 - t / pᵢ)⁻¹` for `0 ≤ t < pᵢ`.
`measureReal_sum_ge_le_exp` bounds the upper tail of their sum: with `μ = ∑ᵢ 1 / pᵢ` and any
`0 < q ≤ minᵢ pᵢ`, for every `λ ≥ 1`

  `P(∑ᵢ Xᵢ ≥ λ μ) ≤ exp (-q μ (λ - 1 - log λ))`.

`measureReal_sum_ge_le_exp_geometric_exponential` states it for the two standard cases, where `μ`
is the mean of the sum: independent numbers of trials `Gᵢ + 1` up to the first success, when `Gᵢ`
has Mathlib's geometric law `geometricMeasure pᵢ` (the number of failures before the first
success), and independent exponential variables of rates `rᵢ`.

## Implementation notes

* The proof is the Chernoff bound (`measure_ge_le_exp_mul_mgf`) at `t = q (1 - 1 / λ)`. The
  product of the moment generating functions (`iIndepFun.mgf_sum`) is bounded through
  `(1 - c a)⁻¹ ≤ (1 - a) ^ (-c)` for `0 ≤ a < 1` and `0 ≤ c ≤ 1` (Bernoulli's inequality,
  `rpow_one_add_le_one_add_mul_self`), with `a = t / q` and `c = q / pᵢ`.
* For the geometric case, `E[exp (t (G + 1))] = p eᵗ / (1 - (1 - p) eᵗ)` is a geometric series,
  and it is at most `p / (p - t)` because `eᵗ (1 - t) ≤ 1`. The exponential case is the moment
  generating function `mgf_id_expMeasure` of `CSLibExt.Bioinformatics.Alignment.ScoreSignificance`.

## References

* S. Janson, *Tail bounds for sums of geometric and exponential variables*, Statistics &
  Probability Letters 135 (2018) (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

-- Bernoulli's inequality in the form used for each factor: `(1 - c a)⁻¹ ≤ (1 - a) ^ (-c)` for
-- `a < 1` and `0 ≤ c ≤ 1`.
private theorem inv_one_sub_mul_le {a c : ℝ} (ha1 : a < 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 - c * a)⁻¹ ≤ exp (-(c * log (1 - a))) := by
  have h1a : 0 < 1 - a := by linarith
  have hb := rpow_one_add_le_one_add_mul_self (s := -a) (by linarith) hc0 hc1
  have hpow : (1 + -a) ^ c = exp (c * log (1 - a)) := by
    rw [← sub_eq_add_neg, rpow_def_of_pos h1a, mul_comm]
  rw [exp_neg, ← hpow]
  exact inv_anti₀ (by rw [hpow]; exact exp_pos _) (by linarith)

/-- **Tail of a sum of variables dominated by exponential laws.** Let $X_1, \dots, X_n$ be
independent real random variables and $p_1, \dots, p_n > 0$ such that, for every $i$ and every
$0 \le t < p_i$, $e^{t X_i}$ is integrable and $\mathbb E[e^{t X_i}] \le (1 - t / p_i)^{-1}$. Let
$\mu = \sum_i 1 / p_i$ and let $0 < q \le p_i$ for every $i$. Then for every $\lambda \ge 1$,
$$\mathbb P\Bigl(\sum_i X_i \ge \lambda \mu\Bigr) \le
\exp\bigl(-q \mu (\lambda - 1 - \log \lambda)\bigr).$$

Source: derived here. Background: S. Janson, *Tail bounds for sums of geometric and exponential
variables*, Statistics & Probability Letters 135 (2018) (not read; unverified). -/
theorem measureReal_sum_ge_le_exp {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i)) {p : ι → ℝ} {q : ℝ} (hq : 0 < q)
    (hqp : ∀ i, q ≤ p i)
    (hX : ∀ i t, 0 ≤ t → t < p i →
      Integrable (fun ω => exp (t * X i ω)) μ ∧ mgf (X i) μ t ≤ (1 - t / p i)⁻¹)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    μ.real {ω | lam * ∑ i, (p i)⁻¹ ≤ ∑ i, X i ω} ≤
      exp (-(q * (∑ i, (p i)⁻¹) * (lam - 1 - log lam))) := by
  have := hind.isProbabilityMeasure
  set M := ∑ i, (p i)⁻¹ with hM
  have hlam0 : 0 < lam := by linarith
  have hp : ∀ i, 0 < p i := fun i => hq.trans_le (hqp i)
  set a := 1 - lam⁻¹ with ha
  have ha0 : 0 ≤ a := sub_nonneg.mpr (inv_le_one_of_one_le₀ hlam)
  have ha1 : a < 1 := by have := inv_pos.mpr hlam0; linarith
  set t := q * a with ht
  have ht0 : 0 ≤ t := mul_nonneg hq.le ha0
  have htp : ∀ i, t < p i := fun i => (mul_lt_of_lt_one_right hq ha1).trans_le (hqp i)
  have hfac : ∀ i, mgf (X i) μ t ≤ exp (-(q * (p i)⁻¹ * log (1 - a))) := by
    intro i
    have h := (hX i t ht0 (htp i)).2
    have hcq : t / p i = q * (p i)⁻¹ * a := by rw [ht, div_eq_mul_inv]; ring
    rw [hcq] at h
    refine h.trans (inv_one_sub_mul_le ha1 (by have := hp i; positivity) ?_)
    rw [← div_eq_mul_inv]
    exact (div_le_one (hp i)).mpr (hqp i)
  have hint : Integrable (fun ω => exp (t * (∑ i, X i) ω)) μ :=
    hind.integrable_exp_mul_sum hmeas fun i _ => (hX i t ht0 (htp i)).1
  have hchern := measure_ge_le_exp_mul_mgf (lam * M) ht0 hint
  rw [hind.mgf_sum hmeas] at hchern
  have hprod : ∏ i, mgf (X i) μ t ≤ exp (-(q * M * log (1 - a))) := by
    calc ∏ i, mgf (X i) μ t ≤ ∏ i, exp (-(q * (p i)⁻¹ * log (1 - a))) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) (fun i _ => hfac i)
      _ = exp (-(q * M * log (1 - a))) := by
          rw [← exp_sum, hM, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hset : {ω | lam * M ≤ ∑ i, X i ω} = {ω | lam * M ≤ (∑ i, X i) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_apply]
  rw [hset]
  refine hchern.trans ?_
  calc exp (-t * (lam * M)) * ∏ i, mgf (X i) μ t ≤
        exp (-t * (lam * M)) * exp (-(q * M * log (1 - a))) :=
        mul_le_mul_of_nonneg_left hprod (exp_pos _).le
    _ = exp (-(q * M * (lam - 1 - log lam))) := by
        rw [← exp_add]
        congr 1
        have h1a : 1 - a = lam⁻¹ := by rw [ha]; ring
        rw [h1a, log_inv, ht, ha]
        field_simp
        ring

-- The number of trials `G + 1` of a geometric law has moment generating function at most that of
-- the exponential law of rate `p`, for every `t < p`.
private theorem mgf_geometric_le {G : Ω → ℕ} {p : unitInterval} (hG : Measurable G)
    (hlaw : μ.map G = geometricMeasure p) (hp : p ≠ 0) {t : ℝ} (htp : t < p) :
    Integrable (fun ω => exp (t * ((G ω : ℝ) + 1))) μ ∧
      mgf (fun ω => (G ω : ℝ) + 1) μ t ≤ (1 - t / p)⁻¹ := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 fun h => hp (Subtype.ext h.symm)
  set x := (1 - (p : ℝ)) * exp t with hx
  have hx0 : 0 ≤ x := mul_nonneg (sub_nonneg.mpr p.2.2) (exp_pos t).le
  have het : exp t * (1 - t) ≤ 1 := by
    simpa [← exp_add] using mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp (-t)] : 1 - t ≤ exp (-t)) (exp_pos t).le
  have hx1 : x < 1 := by
    nlinarith [mul_lt_mul_of_pos_right (show 1 - (p : ℝ) < 1 - t by linarith) (exp_pos t)]
  have hterm : ∀ n : ℕ, ((1 - (p : ℝ)) ^ n * p) • exp (t * ((n : ℝ) + 1)) =
      p * exp t * x ^ n := by
    intro n
    rw [smul_eq_mul, hx, mul_pow, show t * ((n : ℝ) + 1) = n * t + t by ring, exp_add,
      exp_nat_mul]
    ring
  have hmeasf : AEStronglyMeasurable (fun n : ℕ => exp (t * ((n : ℝ) + 1))) (μ.map G) :=
    (Measurable.of_discrete).aestronglyMeasurable
  have hintN : Integrable (fun n : ℕ => exp (t * ((n : ℝ) + 1))) (geometricMeasure p) := by
    rw [integrable_geometricMeasure_iff hp]
    have heq : ∀ n : ℕ, (1 - (p : ℝ)) ^ n * p * ‖exp (t * ((n : ℝ) + 1))‖ = p * exp t * x ^ n :=
      fun n => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← smul_eq_mul ((1 - (p : ℝ)) ^ n * p),
          hterm n]
    exact (summable_congr heq).mpr ((summable_geometric_of_lt_one hx0 hx1).mul_left _)
  refine ⟨(integrable_map_measure hmeasf hG.aemeasurable).mp (hlaw ▸ hintN), ?_⟩
  have hmgf : mgf (fun ω => (G ω : ℝ) + 1) μ t = p * exp t * (1 - x)⁻¹ := by
    change ∫ ω, exp (t * ((G ω : ℝ) + 1)) ∂μ = _
    rw [← integral_map hG.aemeasurable hmeasf, hlaw, integral_geometricMeasure hp]
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hx0 hx1]
  have hpt : 0 < (p : ℝ) - t := by linarith
  rw [hmgf, show (1 - t / (p : ℝ))⁻¹ = p / (p - t) by field_simp, ← div_eq_mul_inv,
    div_le_div_iff₀ (by linarith) hpt, hx]
  nlinarith

-- The exponential law of rate `r`: `mgf_id_expMeasure` read through the law of `Y`, with
-- integrability.
private theorem mgf_exponential_eq {Y : Ω → ℝ} {r : ℝ} (hY : Measurable Y)
    (hlaw : μ.map Y = expMeasure r) (hr : 0 < r) {t : ℝ} (htr : t < r) :
    Integrable (fun ω => exp (t * Y ω)) μ ∧ mgf Y μ t = (1 - t / r)⁻¹ := by
  have hval : mgf Y μ t = (1 - t / r)⁻¹ := by
    rw [← mgf_id_map hY.aemeasurable, hlaw,
      Cslib.Bioinformatics.Alignment.ScoreSignificance.mgf_id_expMeasure hr htr]
    field_simp [(sub_pos.2 htr).ne']
  refine ⟨?_, hval⟩
  have hne : mgf id (μ.map Y) t ≠ 0 := by
    rw [mgf_id_map hY.aemeasurable, hval]
    exact (inv_pos.2 (by rw [sub_pos, div_lt_one hr]; exact htr)).ne'
  have hint : Integrable (fun y => exp (t * id y)) (μ.map Y) := Integrable.of_integral_ne_zero hne
  exact (integrable_map_measure hint.aestronglyMeasurable hY.aemeasurable).mp hint

/-- **Tails of sums of geometric and exponential variables.** Let $0 < q$ and $\lambda \ge 1$.
1. If $G_1, \dots, G_n$ are independent random variables with values in $\mathbb N$ and $G_i$
   has the geometric law with success probability $p_i \in [q, 1]$,
   $\mathbb P(G_i = k) = (1 - p_i)^k p_i$ (the number of failures before the first success),
   then with $\mu = \sum_i 1 / p_i$,
   $$\mathbb P\Bigl(\sum_i (G_i + 1) \ge \lambda \mu\Bigr) \le
   \exp\bigl(-q \mu (\lambda - 1 - \log \lambda)\bigr).$$
2. If $Y_1, \dots, Y_n$ are independent real random variables and $Y_i$ has the exponential law
   of rate $r_i \ge q$, then with $\mu = \sum_i 1 / r_i$,
   $$\mathbb P\Bigl(\sum_i Y_i \ge \lambda \mu\Bigr) \le
   \exp\bigl(-q \mu (\lambda - 1 - \log \lambda)\bigr).$$

Source: derived here. Background: S. Janson, *Tail bounds for sums of geometric and exponential
variables*, Statistics & Probability Letters 135 (2018) (not read; unverified). -/
theorem measureReal_sum_ge_le_exp_geometric_exponential {ι : Type*} [Fintype ι] {q : ℝ}
    (hq : 0 < q) {lam : ℝ} (hlam : 1 ≤ lam) :
    (∀ {G : ι → Ω → ℕ} {p : ι → unitInterval}, iIndepFun G μ → (∀ i, Measurable (G i)) →
      (∀ i, μ.map (G i) = geometricMeasure (p i)) → (∀ i, q ≤ p i) →
      μ.real {ω | lam * ∑ i, ((p i : ℝ))⁻¹ ≤ ∑ i, ((G i ω : ℝ) + 1)} ≤
        exp (-(q * (∑ i, ((p i : ℝ))⁻¹) * (lam - 1 - log lam)))) ∧
    (∀ {Y : ι → Ω → ℝ} {r : ι → ℝ}, iIndepFun Y μ → (∀ i, Measurable (Y i)) →
      (∀ i, μ.map (Y i) = expMeasure (r i)) → (∀ i, q ≤ r i) →
      μ.real {ω | lam * ∑ i, (r i)⁻¹ ≤ ∑ i, Y i ω} ≤
        exp (-(q * (∑ i, (r i)⁻¹) * (lam - 1 - log lam)))) := by
  refine ⟨fun {G p} hind hG hlaw hqp => ?_, fun {Y r} hind hY hlaw hqr => ?_⟩
  · have hp : ∀ i, p i ≠ 0 := fun i h => (hq.trans_le (hqp i)).ne' (by simp [h])
    exact measureReal_sum_ge_le_exp (X := fun i ω => (G i ω : ℝ) + 1)
      (hind.comp (fun _ (k : ℕ) => (k : ℝ) + 1) fun _ => Measurable.of_discrete)
      (fun i => (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ) + 1)).comp (hG i))
      (p := fun i => (p i : ℝ)) hq hqp
      (fun i _ _ htp => mgf_geometric_le (hG i) (hlaw i) (hp i) htp) hlam
  · exact measureReal_sum_ge_le_exp hind hY hq hqr (fun i _ _ htr =>
      let h := mgf_exponential_eq (hY i) (hlaw i) (hq.trans_le (hqr i)) htr
      ⟨h.1, h.2.le⟩) hlam

end Cslib.Probability
