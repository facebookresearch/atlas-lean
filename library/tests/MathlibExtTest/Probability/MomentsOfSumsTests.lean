/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MomentsOfSums
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Basic

/-!
# Tests for moments of sums of independent variables

* One nonnegative variable: the lower bound is Jensen's inequality.
* One fair sign: constants for which the square-function inequality holds for it satisfy
  `c ≤ 1 ≤ C`, and constants for which the bound by the sum of moments holds for it satisfy
  `k ≤ 1 ≤ 2 K`.
* Two independent fair coins with values `0` and `1` and `q = 2`: `E S^2 = 3/2`, the sum of the
  second moments is `1` and the squared mean is `1`, so the upper bound `3/2 ≤ 1 + 1` holds.
* `n` independent fair signs: `E S^2 = n` and `E S^4 = 3 n^2 - 2 n`.
* Variables that are `0`: both sides of the square-function inequality are `0`.

In `one_sign_square_function` and `one_sign_moments` the inequality for one fair sign is taken
as a hypothesis on the constants: it is the conclusion of `square_function` or
`moments_and_variances` for this sign. Every other hypothesis of the statements is proved.
-/

open Finset MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.MomentsOfSums

namespace MathlibExtTest.Probability.MomentsOfSums

/-- **The fair coin is the measure on the Booleans with mass $1/2$ at each value.** -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

-- The fair coin gives mass `1/2` to each side.
private theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin]

-- The fair coin is a probability measure.
private theorem isProbabilityMeasure_coin : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

-- The integral over `n` independent fair coins is the average over the `2^n` outcomes.
private theorem integral_coins {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∫ s, f s ∂(Measure.pi fun _ : Fin n => coin) = ∑ s, f s / 2 ^ n := by
  have := isProbabilityMeasure_coin
  rw [integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun s _ => ?_
  rw [measureReal_def, Measure.pi_singleton]
  simp only [coin_singleton, prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  rw [inv_pow, inv_mul_eq_div]

-- The sign `1` or `-1` of a Boolean.
private def sgn (b : Bool) : ℝ := if b then 1 else -1

-- Sums over the outcomes of `n + 1` coins split by the first coin.
private theorem sum_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin n → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) (fun x => f (Fin.consEquiv _ x)) f
    (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  rfl

-- The sums of the squares of the sums of `n` signs over the `2^n` sign vectors.
private theorem sum_sq_signs (n : ℕ) :
    ∑ s : Fin n → Bool, (∑ j, sgn (s j)) ^ 2 = n * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have e : ∀ T : ℝ, (sgn true + T) ^ 2 + (sgn false + T) ^ 2 = 2 * T ^ 2 + 2 :=
      fun T => by simp only [sgn]; norm_num; ring
    simp only [e, sum_add_distrib, ← mul_sum, ih]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring

-- The sums of the fourth powers of the sums of `n` signs over the `2^n` sign vectors.
private theorem sum_four_signs (n : ℕ) :
    ∑ s : Fin n → Bool, (∑ j, sgn (s j)) ^ 4 = (3 * n ^ 2 - 2 * n) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := sum_sq_signs n
    rw [sum_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have e : ∀ T : ℝ, (sgn true + T) ^ 4 + (sgn false + T) ^ 4 = 2 * T ^ 4 + 12 * T ^ 2 + 2 :=
      fun T => by simp only [sgn]; norm_num; ring
    simp only [e, sum_add_distrib, ← mul_sum, ih, h2]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring

-- The integral over one fair coin.
private theorem integral_one_coin (f : (Fin 1 → Bool) → ℝ) :
    ∫ s, f s ∂(Measure.pi fun _ : Fin 1 => coin) =
      (f (fun _ => true) + f (fun _ => false)) / 2 := by
  rw [integral_coins, sum_succ]
  simp only [Fintype.sum_unique, pow_one]
  rw [add_div]
  congr 2 <;> congr 1 <;> funext j <;> fin_cases j <;> rfl

/-- **For one nonnegative measurable random variable $Y$ with a finite moment of order $q \ge 1$
on a probability space, $(\mathbb E Y)^q \le \mathbb E[Y^q]$.** -/
theorem one_term {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {q : ℝ} (hq : 1 ≤ q) (hY : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω)
    (hmem : MemLp Y (ENNReal.ofReal q) μ) : (∫ ω, Y ω ∂μ) ^ q ≤ ∫ ω, Y ω ^ q ∂μ := by
  have h := (nonnegative_sums (Y := fun _ : Fin 1 => Y) hq (fun _ => hY) (fun _ => hnn)
    (fun _ => hmem)).1
  simpa using (le_max_right _ _).trans h

-- One fair sign on one coin: measurable, independent, in every `L^p`, centred.
private theorem one_sign_facts (p : ℝ) :
    let X : Fin 1 → (Fin 1 → Bool) → ℝ := fun j s => if s j then 1 else -1
    (∀ j, Measurable (X j)) ∧ iIndepFun X (Measure.pi fun _ : Fin 1 => coin) ∧
      (∀ j, MemLp (X j) (ENNReal.ofReal p) (Measure.pi fun _ : Fin 1 => coin)) ∧
      (∀ j, ∫ s, X j s ∂(Measure.pi fun _ : Fin 1 => coin) = 0) ∧
      (∀ s, |∑ j, X j s| ^ p = 1) ∧ (∀ s, (∑ j, X j s ^ 2) ^ (p / 2) = 1) ∧
      (∀ s j, |X j s| ^ p = 1) ∧ (∀ s j, X j s ^ 2 = 1) := by
  intro X
  have := isProbabilityMeasure_coin
  refine ⟨fun j => measurable_of_countable _,
    iIndepFun_pi (X := fun _ (b : Bool) => if b = true then (1 : ℝ) else -1)
      fun j => (measurable_of_countable _).aemeasurable,
    fun j => MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => by simp only [X]; split_ifs <;> simp),
    fun j => ?_, fun s => ?_, fun s => ?_, fun s j => ?_, fun s j => ?_⟩
  · rw [integral_one_coin]
    fin_cases j
    simp [X]
  all_goals simp only [X, Fin.sum_univ_one]
  all_goals split_ifs <;> simp

/-- **Constants $c$ and $C$ for which
$c\,\mathbb E[(\sum_j X_j^2)^{p/2}] \le \mathbb E|\sum_j X_j|^p$ and
$\mathbb E|\sum_j X_j|^p \le C\,\mathbb E[(\sum_j X_j^2)^{p/2}]$ hold for one fair sign $X_1$
with values $\pm 1$ satisfy $c \le 1 \le C$.** -/
theorem one_sign_square_function {p : ℝ} {c C : ℝ}
    (h : ∀ X : Fin 1 → (Fin 1 → Bool) → ℝ, (∀ j, Measurable (X j)) →
      iIndepFun X (Measure.pi fun _ => coin) →
      (∀ j, MemLp (X j) (ENNReal.ofReal p) (Measure.pi fun _ => coin)) →
      (∀ j, ∫ s, X j s ∂(Measure.pi fun _ => coin) = 0) →
      c * ∫ s, (∑ j, X j s ^ 2) ^ (p / 2) ∂(Measure.pi fun _ => coin) ≤
          ∫ s, |∑ j, X j s| ^ p ∂(Measure.pi fun _ => coin) ∧
        ∫ s, |∑ j, X j s| ^ p ∂(Measure.pi fun _ => coin) ≤
          C * ∫ s, (∑ j, X j s ^ 2) ^ (p / 2) ∂(Measure.pi fun _ => coin)) :
    c ≤ 1 ∧ 1 ≤ C := by
  have := isProbabilityMeasure_coin
  obtain ⟨hm, hi, hl, h0, h1, h2, -, -⟩ := one_sign_facts p
  obtain ⟨hc, hC⟩ := h _ hm hi hl h0
  simp only [h1, h2, integral_const, probReal_univ, smul_eq_mul, mul_one] at hc hC
  exact ⟨hc, hC⟩

/-- **Constants $k$ and $K$ for which
$k \max(\sum_j \mathbb E|X_j|^p, (\sum_j \mathbb E X_j^2)^{p/2}) \le \mathbb E|\sum_j X_j|^p
\le K (\sum_j \mathbb E|X_j|^p + (\sum_j \mathbb E X_j^2)^{p/2})$ holds for one fair sign $X_1$
with values $\pm 1$ satisfy $k \le 1 \le 2K$.** -/
theorem one_sign_moments {p : ℝ} {k K : ℝ}
    (h : ∀ X : Fin 1 → (Fin 1 → Bool) → ℝ, (∀ j, Measurable (X j)) →
      iIndepFun X (Measure.pi fun _ => coin) →
      (∀ j, MemLp (X j) (ENNReal.ofReal p) (Measure.pi fun _ => coin)) →
      (∀ j, ∫ s, X j s ∂(Measure.pi fun _ => coin) = 0) →
      k * max (∑ j, ∫ s, |X j s| ^ p ∂(Measure.pi fun _ => coin))
          ((∑ j, ∫ s, X j s ^ 2 ∂(Measure.pi fun _ => coin)) ^ (p / 2)) ≤
          ∫ s, |∑ j, X j s| ^ p ∂(Measure.pi fun _ => coin) ∧
        ∫ s, |∑ j, X j s| ^ p ∂(Measure.pi fun _ => coin) ≤
          K * (∑ j, ∫ s, |X j s| ^ p ∂(Measure.pi fun _ => coin) +
            (∑ j, ∫ s, X j s ^ 2 ∂(Measure.pi fun _ => coin)) ^ (p / 2))) :
    k ≤ 1 ∧ 1 ≤ 2 * K := by
  have := isProbabilityMeasure_coin
  obtain ⟨hm, hi, hl, h0, -, -, h3, h4⟩ := one_sign_facts p
  obtain ⟨hk, hK⟩ := h _ hm hi hl h0
  simp only [h3, h4, integral_const, probReal_univ, smul_eq_mul, mul_one, Fin.sum_univ_one,
    Real.one_rpow, max_self] at hk hK
  exact ⟨hk, by linarith⟩

/-- **For two independent fair coins $Y_1, Y_2$ with values $0$ and $1$ and $S = Y_1 + Y_2$,
$\mathbb E[S^2] = 3/2$, $\mathbb E[Y_1^2] + \mathbb E[Y_2^2] = 1$ and $(\mathbb E S)^2 = 1$, and
the upper bound for $q = 2$ holds: $\mathbb E[S^2] \le \mathbb E[Y_1^2] + \mathbb E[Y_2^2] +
(\mathbb E S)^2$, that is $3/2 \le 2$.** -/
theorem two_coins :
    let Y : Fin 2 → (Fin 2 → Bool) → ℝ := fun j s => if s j then 1 else 0
    ∫ s, (∑ j, Y j s) ^ (2 : ℝ) ∂(Measure.pi fun _ => coin) = 3 / 2 ∧
      ∑ j, ∫ s, Y j s ^ (2 : ℝ) ∂(Measure.pi fun _ => coin) = 1 ∧
      (∫ s, ∑ j, Y j s ∂(Measure.pi fun _ => coin)) ^ (2 : ℝ) = 1 ∧
      ∫ s, (∑ j, Y j s) ^ (2 : ℝ) ∂(Measure.pi fun _ => coin) ≤
        ∑ j, ∫ s, Y j s ^ (2 : ℝ) ∂(Measure.pi fun _ => coin) +
          (∫ s, ∑ j, Y j s ∂(Measure.pi fun _ => coin)) ^ (2 : ℝ) := by
  intro Y
  have := isProbabilityMeasure_coin
  have hind : iIndepFun Y (Measure.pi fun _ : Fin 2 => coin) :=
    iIndepFun_pi (X := fun _ (b : Bool) => if b = true then (1 : ℝ) else 0)
      fun j => (measurable_of_countable _).aemeasurable
  have hmem : ∀ j, MemLp (Y j) (ENNReal.ofReal 2) (Measure.pi fun _ : Fin 2 => coin) :=
    fun j => MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => by simp only [Y]; split_ifs <;> simp)
  have hup := (nonnegative_sums (le_of_lt one_lt_two) (fun j => measurable_of_countable (Y j))
    (fun j s => by simp only [Y]; split_ifs <;> norm_num) hmem).2.1 hind le_rfl
  refine ⟨?_, ?_, ?_, hup⟩ <;>
    simp only [Y, Fin.sum_univ_two, integral_coins, sum_succ, Fintype.sum_unique, Fin.cons_zero,
      Fin.cons_one, Real.rpow_two] <;>
    norm_num

/-- **For $n$ independent fair signs $\varepsilon_1, \dots, \varepsilon_n$ with values $\pm 1$ and
$S = \sum_j \varepsilon_j$, $\mathbb E[S^2] = n$ and $\mathbb E[S^4] = 3n^2 - 2n$.** -/
theorem fair_signs (n : ℕ) :
    ∫ s, (∑ j : Fin n, if s j then (1 : ℝ) else -1) ^ 2 ∂(Measure.pi fun _ => coin) = n ∧
      ∫ s, (∑ j : Fin n, if s j then (1 : ℝ) else -1) ^ 4 ∂(Measure.pi fun _ => coin) =
        3 * n ^ 2 - 2 * n := by
  have h2 := sum_sq_signs n
  have h4 := sum_four_signs n
  simp only [sgn] at h2 h4
  rw [integral_coins, integral_coins, ← sum_div, ← sum_div, h2, h4]
  constructor <;> field_simp

/-- **For $n$ random variables $X_1, \dots, X_n$ that are all $0$ on a probability space and a real
$p > 0$, $\mathbb E|\sum_j X_j|^p = 0$ and $\mathbb E[(\sum_j X_j^2)^{p/2}] = 0$.** -/
theorem zero_variables {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) {p : ℝ}
    (hp : 0 < p) :
    ∫ _ω, |∑ _j : Fin n, (0 : ℝ)| ^ p ∂μ = 0 ∧
      ∫ _ω, (∑ _j : Fin n, (0 : ℝ) ^ 2) ^ (p / 2) ∂μ = 0 := by
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (by positivity : p / 2 ≠ 0)]

end MathlibExtTest.Probability.MomentsOfSums
