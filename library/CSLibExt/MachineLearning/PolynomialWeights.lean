/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Polynomial weights: the algorithm and its regret

Prediction with expert advice on a finite set `K` of `n` experts. In round `t` the learner plays a
distribution `pₜ` on `K`, then sees a loss vector `ℓₜ : K → ℝ` and suffers the expected loss
`⟨pₜ, ℓₜ⟩ = ∑ᵢ pₜ(i) ℓₜ(i)`. The multiplicative weights algorithm in its polynomial form keeps a
weight per expert, starts every weight at `1`, and multiplies the weight of expert `i` by
`1 - η ℓₜ(i)` after round `t`; it plays the normalized weights.

## Main results

* `polynomialWeights`: the algorithm, for every real learning rate `η` and real losses.
* `polynomialWeights_regret`: (1) for losses in `[-1, 1]` and `0 < η ≤ 1/2`, the total expected
  loss is at most `∑ₜ ℓₜ(i) + η ∑ₜ |ℓₜ(i)| + log n / η` for every expert `i`; (2) for losses in
  `[0, 1]` and `T ≥ 1` rounds, the capped rate `η = min (√(log n / T)) (1/2)` has regret at most
  `2 √(T log n)` against every expert.

## Implementation notes

The loss sequence is a function `ℕ → K → ℝ`, and the play in round `t` reads only the losses of
the rounds before `t`. The proof of (1) follows Arora, Hazan and Kale: the total weight shrinks by
the factor `1 - η ⟨pₜ, ℓₜ⟩` in round `t`, so its logarithm is at most `log n - η ∑ₜ ⟨pₜ, ℓₜ⟩`,
while the weight of expert `i` has logarithm `∑ₜ log (1 - η ℓₜ(i)) ≥ -η ∑ₜ ℓₜ(i) - η² ∑ₜ ℓₜ(i)²`
by `log (1 - y) ≥ -y - y²` for `|y| ≤ 1/2`. For (2), the rate `√(log n / T)` gives `2 √(T log n)`
when it is at most `1/2`; otherwise `T < 4 log n` and the regret is at most `T ≤ 2 √(T log n)`.
With one expert the capped rate is `0` and the regret is `0`.

## References

* A. Blum and Y. Mansour, *Learning, regret minimization, and equilibria*, in N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press (2007), Chapter 4, Section 4.3 (the Polynomial Weights algorithm and
  Theorem 4.6); read in the authors' copy.
* S. Arora, E. Hazan and S. Kale, *The multiplicative weights update method: a meta-algorithm and
  applications*, Theory of Computing 8 (2012), 121–164, Figure 1 and Theorem 2.1; the published
  version, open access.
-/

@[expose] public section

namespace Cslib.MachineLearning.PolynomialWeights

open Finset

variable {K : Type*} [Fintype K]

-- The weights after the first `t` rounds: every weight starts at `1`, and after round `s` the
-- weight of expert `i` is multiplied by `1 - η ℓ s i`.
noncomputable def weight (η : ℝ) (ℓ : ℕ → K → ℝ) : ℕ → K → ℝ
  | 0 => fun _ => 1
  | t + 1 => fun i => weight η ℓ t i * (1 - η * ℓ t i)

/-- **Multiplicative weights (polynomial weights) algorithm.** On a finite set `K` of experts,
with learning rate `η` and loss vectors `ℓ 0, ℓ 1, …` in `K → ℝ`, every expert starts with
weight `w₀(i) = 1` and the weights are updated by `wₜ₊₁(i) = wₜ(i) (1 - η ℓₜ(i))`. In round `t`
the algorithm plays `pₜ(i) = wₜ(i) / ∑ⱼ wₜ(j)`, read as `0` when the total weight is `0`.

Source: introduced here, for every real learning rate and all real losses, after the
Polynomial Weights algorithm of Blum and Mansour (*Learning, regret minimization, and
equilibria*, in *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 4,
Section 4.3, p. 13, Polynomial Weights algorithm box in
[Blum's CMU copy](https://www.cs.cmu.edu/~avrim/ML07/avrim/Papers/regret-chapter.pdf)),
which is stated there for losses in `[0, 1]`, and the Multiplicative Weights algorithm of
Arora, Hazan and Kale (Theory of Computing 8, 2012, Figure 1, the published version, open access),
which is stated there for `η ≤ 1/2` and losses in `[-1, 1]`. -/
noncomputable def polynomialWeights (η : ℝ) (ℓ : ℕ → K → ℝ) (t : ℕ) (i : K) : ℝ :=
  weight η ℓ t i / ∑ j, weight η ℓ t j

omit [Fintype K] in
-- The weight of expert `i` after `t` rounds is the product of its `t` factors.
theorem weight_eq_prod (η : ℝ) (ℓ : ℕ → K → ℝ) (t : ℕ) (i : K) :
    weight η ℓ t i = ∏ s ∈ range t, (1 - η * ℓ s i) := by
  induction t with
  | zero => simp [weight]
  | succ t ih => rw [prod_range_succ, ← ih, weight]

omit [Fintype K] in
-- Every weight stays positive while each factor `1 - η ℓ s i` is positive.
theorem weight_pos {η : ℝ} {ℓ : ℕ → K → ℝ} {t : ℕ} (h : ∀ s < t, ∀ i, η * ℓ s i < 1) (i : K) :
    0 < weight η ℓ t i := by
  rw [weight_eq_prod]
  exact prod_pos fun s hs => sub_pos.2 (h s (mem_range.1 hs) i)

-- The play in round `t` sums to `1` when the weights are positive.
theorem sum_polynomialWeights [Nonempty K] {η : ℝ} {ℓ : ℕ → K → ℝ} {t : ℕ}
    (h : ∀ s < t, ∀ i, η * ℓ s i < 1) : ∑ i, polynomialWeights η ℓ t i = 1 := by
  have hpos : 0 < ∑ j, weight η ℓ t j :=
    sum_pos (fun j _ => weight_pos h j) univ_nonempty
  simp only [polynomialWeights, ← sum_div]
  exact div_self hpos.ne'

-- Round `t` multiplies the total weight by `1 - η ⟨pₜ, ℓₜ⟩`.
theorem sum_weight_succ (η : ℝ) (ℓ : ℕ → K → ℝ) (t : ℕ) (h : ∑ j, weight η ℓ t j ≠ 0) :
    ∑ i, weight η ℓ (t + 1) i =
      (∑ j, weight η ℓ t j) * (1 - η * ∑ i, polynomialWeights η ℓ t i * ℓ t i) := by
  simp only [weight, polynomialWeights, mul_sub, mul_one, sum_sub_distrib, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  field_simp

-- `log (1 - y) ≥ -y - y²` for `|y| ≤ 1/2`, from the fourth-order Taylor bound of the logarithm.
theorem le_log_one_minus_of_abs_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) :
    -y - y ^ 2 ≤ Real.log (1 - y) := by
  have hlt : |y| < 1 := hy.trans_lt (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le hlt 4
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h
  set a := |y| with ha
  have ha0 : 0 ≤ a := abs_nonneg y
  have hsq : y ^ 2 = a ^ 2 := (sq_abs y).symm
  have hcube : -(a ^ 3) ≤ y ^ 3 := by
    have := abs_le.1 (le_of_eq (abs_pow y 3)) |>.1
    rw [← ha] at this
    linarith [neg_abs_le (y ^ 3), abs_pow y 3]
  have hfour : y ^ 4 = a ^ 4 := by rw [ha, ← abs_pow, abs_of_nonneg (by positivity)]
  have hden : 1 / 2 ≤ 1 - a := by linarith
  have hfive : a ^ 5 / (1 - a) ≤ 2 * a ^ 5 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg ha0 5]
  have hlow := (abs_le.1 h).1
  have ha2 : a ^ 3 ≤ a ^ 2 / 2 := by nlinarith [pow_nonneg ha0 2]
  have ha3 : a ^ 4 ≤ a ^ 2 / 4 := by nlinarith [pow_nonneg ha0 2]
  have ha4 : a ^ 5 ≤ a ^ 2 / 8 := by nlinarith [pow_nonneg ha0 2, pow_nonneg ha0 3]
  nlinarith

-- One expert's weight against the total: `-η ∑ₜ ℓₜ(i) - η² ∑ₜ ℓₜ(i)² ≤ log n - η L` for losses in
-- `[-1, 1]` and `0 < η ≤ 1/2`, where `L` is the algorithm's total expected loss.
theorem log_bounds_sq {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) {ℓ : ℕ → K → ℝ} {T : ℕ}
    (hℓ : ∀ t < T, ∀ j, ℓ t j ∈ Set.Icc (-1 : ℝ) 1) (i : K) :
    -η * ∑ t ∈ range T, ℓ t i - η ^ 2 * ∑ t ∈ range T, ℓ t i ^ 2 ≤
      Real.log (Fintype.card K) -
        η * ∑ t ∈ range T, ∑ j, polynomialWeights η ℓ t j * ℓ t j := by
  have : Nonempty K := ⟨i⟩
  -- every factor is at least `1/2`
  have hfac : ∀ t < T, ∀ j, |η * ℓ t j| ≤ 1 / 2 := fun t ht j => by
    rw [abs_mul, abs_of_pos hη]
    have := abs_le.2 ⟨(hℓ t ht j).1, (hℓ t ht j).2⟩
    nlinarith [abs_nonneg (ℓ t j)]
  have hlt : ∀ s < T, ∀ j, η * ℓ s j < 1 := fun s hs j =>
    (le_abs_self _).trans_lt ((hfac s hs j).trans_lt (by norm_num))
  -- the total weight
  have htotal : ∀ t ≤ T, 0 < ∑ j, weight η ℓ t j ∧ Real.log (∑ j, weight η ℓ t j) ≤
      Real.log (Fintype.card K) -
        η * ∑ s ∈ range t, ∑ j, polynomialWeights η ℓ s j * ℓ s j := by
    intro t ht
    induction t with
    | zero =>
      simp only [weight, sum_const, card_univ, nsmul_eq_mul, mul_one, range_zero, sum_empty,
        mul_zero, sub_zero, le_refl, and_true]
      exact_mod_cast Fintype.card_pos
    | succ t ih =>
      obtain ⟨hpos, hlog⟩ := ih (Nat.le_of_succ_le ht)
      have htT : t < T := ht
      have hF : |∑ j, polynomialWeights η ℓ t j * ℓ t j| ≤ 1 := by
        have h0 : ∀ j, 0 ≤ polynomialWeights η ℓ t j := fun j =>
          div_nonneg (weight_pos (fun s hs => hlt s (hs.trans htT)) j).le
            (sum_nonneg fun k _ => (weight_pos (fun s hs => hlt s (hs.trans htT)) k).le)
        have h1 : ∑ j, polynomialWeights η ℓ t j = 1 :=
          sum_polynomialWeights (fun s hs => hlt s (hs.trans htT))
        rw [abs_le]
        constructor
        · calc (-1 : ℝ) = ∑ j, polynomialWeights η ℓ t j * (-1) := by
                rw [← sum_mul, h1]; ring
          _ ≤ _ := sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hℓ t htT j).1 (h0 j)
        · calc ∑ j, polynomialWeights η ℓ t j * ℓ t j
              ≤ ∑ j, polynomialWeights η ℓ t j * 1 := sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hℓ t htT j).2 (h0 j)
            _ = 1 := by rw [← sum_mul, h1, one_mul]
      have hfacF : 0 < 1 - η * ∑ j, polynomialWeights η ℓ t j * ℓ t j := by
        have := abs_le.1 hF
        nlinarith
      rw [sum_weight_succ η ℓ t hpos.ne']
      refine ⟨mul_pos hpos hfacF, ?_⟩
      rw [Real.log_mul hpos.ne' hfacF.ne', sum_range_succ, mul_add]
      have := Real.log_le_sub_one_of_pos hfacF
      linarith
  obtain ⟨hpos, hlog⟩ := htotal T le_rfl
  -- the weight of expert `i`
  have hwi : 0 < weight η ℓ T i := weight_pos hlt i
  have hwle : weight η ℓ T i ≤ ∑ j, weight η ℓ T j :=
    single_le_sum (fun j _ => (weight_pos hlt j).le) (mem_univ i)
  have hlogi : Real.log (weight η ℓ T i) = ∑ t ∈ range T, Real.log (1 - η * ℓ t i) := by
    rw [weight_eq_prod, Real.log_prod]
    intro s hs
    exact (sub_pos.2 (hlt s (mem_range.1 hs) i)).ne'
  have hterm : ∀ t ∈ range T, -η * ℓ t i - η ^ 2 * ℓ t i ^ 2 ≤ Real.log (1 - η * ℓ t i) := by
    intro t ht
    have h1 := le_log_one_minus_of_abs_le_half (hfac t (mem_range.1 ht) i)
    rw [mul_pow] at h1
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← hlogi] at hsum
  have := Real.log_le_log hwi hwle
  linarith

/-- **Regret of polynomial weights.** Let `K` be a finite set of `n` experts and `pₜ` the play of
the multiplicative weights (polynomial weights) algorithm with rate `η` on the loss vectors
`ℓ 0, ℓ 1, …`.

1. If `0 < η ≤ 1/2` and every loss of the first `T` rounds lies in `[-1, 1]`, then for every
   expert `i`, `∑_{t<T} ⟨pₜ, ℓₜ⟩ ≤ ∑_{t<T} ℓₜ(i) + η ∑_{t<T} |ℓₜ(i)| + log n / η`.
2. If `T ≥ 1` and every loss of the first `T` rounds lies in `[0, 1]`, then with the capped rate
   `η = min (√(log n / T)) (1/2)` the regret against every expert `i`,
   `∑_{t<T} ⟨pₜ, ℓₜ⟩ - ∑_{t<T} ℓₜ(i)`, is at most `2 √(T log n)`.

Source: Arora, Hazan and Kale (Theory of Computing 8, 2012, the published version, open access),
Theorem 2.1 (item 1); Blum and Mansour (*Learning, regret minimization, and equilibria*, in
*Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 4, Section 4.3,
[Blum's CMU copy](https://www.cs.cmu.edu/~avrim/ML07/avrim/Papers/regret-chapter.pdf)),
Theorem 4.6 and its capped-rate consequence on p. 13 (item 2). -/
theorem polynomialWeights_regret :
    (∀ (η : ℝ) (ℓ : ℕ → K → ℝ) (T : ℕ) (i : K), 0 < η → η ≤ 1 / 2 →
        (∀ t < T, ∀ j, ℓ t j ∈ Set.Icc (-1 : ℝ) 1) →
        ∑ t ∈ range T, ∑ j, polynomialWeights η ℓ t j * ℓ t j ≤
          ∑ t ∈ range T, ℓ t i + η * ∑ t ∈ range T, |ℓ t i| +
            Real.log (Fintype.card K) / η) ∧
    (∀ (ℓ : ℕ → K → ℝ) (T : ℕ) (i : K), 1 ≤ T → (∀ t < T, ∀ j, ℓ t j ∈ Set.Icc (0 : ℝ) 1) →
        ∑ t ∈ range T, ∑ j,
            polynomialWeights (min √(Real.log (Fintype.card K) / T) (1 / 2)) ℓ t j * ℓ t j -
          ∑ t ∈ range T, ℓ t i ≤ 2 * √(T * Real.log (Fintype.card K))) := by
  have item1 : ∀ (η : ℝ) (ℓ : ℕ → K → ℝ) (T : ℕ) (i : K), 0 < η → η ≤ 1 / 2 →
      (∀ t < T, ∀ j, ℓ t j ∈ Set.Icc (-1 : ℝ) 1) →
      ∑ t ∈ range T, ∑ j, polynomialWeights η ℓ t j * ℓ t j ≤
        ∑ t ∈ range T, ℓ t i + η * ∑ t ∈ range T, |ℓ t i| +
          Real.log (Fintype.card K) / η := by
    intro η ℓ T i hη hη2 hℓ
    have h := log_bounds_sq hη hη2 hℓ i
    -- `ℓ² ≤ |ℓ|` for losses in `[-1, 1]`
    have hsq : ∑ t ∈ range T, ℓ t i ^ 2 ≤ ∑ t ∈ range T, |ℓ t i| :=
      sum_le_sum fun t ht => by
        have ht' := mem_range.1 ht
        have habs : |ℓ t i| ≤ 1 := abs_le.2 ⟨(hℓ t ht' i).1, (hℓ t ht' i).2⟩
        rw [← sq_abs]
        nlinarith [abs_nonneg (ℓ t i)]
    have hsq' := mul_le_mul_of_nonneg_left hsq (sq_nonneg η)
    have key : η * ∑ t ∈ range T, ∑ j, polynomialWeights η ℓ t j * ℓ t j ≤
        η * (∑ t ∈ range T, ℓ t i + η * ∑ t ∈ range T, |ℓ t i| +
          Real.log (Fintype.card K) / η) := by
      rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
      nlinarith
    exact le_of_mul_le_mul_left key hη
  refine ⟨item1, ?_⟩
  intro ℓ T i hT hℓ
  have : Nonempty K := ⟨i⟩
  set n : ℝ := (Fintype.card K : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set η := min √(Real.log n / T) (1 / 2) with hηdef
  have hη0 : 0 ≤ η := le_min (Real.sqrt_nonneg _) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hlt : ∀ s < T, ∀ j, η * ℓ s j < 1 := fun s hs j => by
    have := (hℓ s hs j).2
    nlinarith [(hℓ s hs j).1]
  -- the trivial bound: the regret is at most `T`
  have htriv : ∑ t ∈ range T, ∑ j, polynomialWeights η ℓ t j * ℓ t j -
      ∑ t ∈ range T, ℓ t i ≤ T := by
    have h1 : ∑ t ∈ range T, ∑ j, polynomialWeights η ℓ t j * ℓ t j ≤ ∑ t ∈ range T, (1 : ℝ) := by
      refine sum_le_sum fun t ht => ?_
      have ht' := mem_range.1 ht
      have h0 : ∀ j, 0 ≤ polynomialWeights η ℓ t j := fun j =>
        div_nonneg (weight_pos (fun s hs => hlt s (hs.trans ht')) j).le
          (sum_nonneg fun k _ => (weight_pos (fun s hs => hlt s (hs.trans ht')) k).le)
      calc ∑ j, polynomialWeights η ℓ t j * ℓ t j
          ≤ ∑ j, polynomialWeights η ℓ t j * 1 :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hℓ t ht' j).2 (h0 j)
        _ = 1 := by rw [← sum_mul, sum_polynomialWeights fun s hs => hlt s (hs.trans ht'),
            one_mul]
    have h2 : 0 ≤ ∑ t ∈ range T, ℓ t i := sum_nonneg fun t ht => (hℓ t (mem_range.1 ht) i).1
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    linarith
  rcases eq_or_lt_of_le hlogn with hlog0 | hlogpos
  · -- one expert: `log n = 0`, so the bound is `0` and the regret is `0`
    have hn1' : Fintype.card K = 1 := by
      have : n = 1 := Real.eq_one_of_pos_of_log_eq_zero (by linarith) hlog0.symm
      rw [hn] at this
      exact_mod_cast this
    have hsub : Subsingleton K := Fintype.card_le_one_iff_subsingleton.1 hn1'.le
    have hreg : ∑ t ∈ range T, ∑ j, polynomialWeights η ℓ t j * ℓ t j =
        ∑ t ∈ range T, ℓ t i := by
      refine sum_congr rfl fun t ht => ?_
      have ht' := mem_range.1 ht
      have h1 := sum_polynomialWeights (K := K) (fun s hs => hlt s (hs.trans ht'))
      rw [Fintype.sum_subsingleton _ i] at h1 ⊢
      rw [h1, one_mul]
    rw [hreg, sub_self, ← hlog0, mul_zero, Real.sqrt_zero, mul_zero]
  · by_cases hcap : √(Real.log n / T) ≤ 1 / 2
    · -- the rate is `√(log n / T)`
      have hηeq : η = √(Real.log n / T) := min_eq_left hcap
      have hηpos : 0 < η := by
        rw [hηeq]
        exact Real.sqrt_pos.2 (div_pos hlogpos hTpos)
      have h := item1 η ℓ T i hηpos hη2 (fun t ht j => ⟨by linarith [(hℓ t ht j).1],
        (hℓ t ht j).2⟩)
      have habs : ∑ t ∈ range T, |ℓ t i| ≤ T := by
        calc ∑ t ∈ range T, |ℓ t i| ≤ ∑ t ∈ range T, (1 : ℝ) := sum_le_sum fun t ht => by
              rw [abs_of_nonneg (hℓ t (mem_range.1 ht) i).1]
              exact (hℓ t (mem_range.1 ht) i).2
          _ = T := by simp
      have hηsq : η ^ 2 = Real.log n / T := by
        rw [hηeq, Real.sq_sqrt (div_nonneg hlogn hTpos.le)]
      have hlogeq : Real.log n = η ^ 2 * T := by
        rw [hηsq, div_mul_cancel₀ _ hTpos.ne']
      have hsqrt : √(T * Real.log n) = η * T := by
        rw [show (T : ℝ) * Real.log n = (η * T) ^ 2 by rw [hlogeq]; ring]
        exact Real.sqrt_sq (by positivity)
      have hsqrt2 : Real.log n / η = η * T := by
        rw [div_eq_iff hηpos.ne', hlogeq]
        ring
      have hηA : η * ∑ t ∈ range T, |ℓ t i| ≤ η * T :=
        mul_le_mul_of_nonneg_left habs hηpos.le
      linarith
    · -- the rate is `1/2`, and `T < 4 log n`
      push Not at hcap
      have hT4 : (T : ℝ) < 4 * Real.log n := by
        have h1 : (1 / 2 : ℝ) ^ 2 < Real.log n / T := by
          have := (Real.lt_sqrt (by norm_num)).1 hcap
          linarith
        rw [lt_div_iff₀ hTpos] at h1
        linarith
      have h2 : (T : ℝ) / 2 ≤ √(T * Real.log n) := by
        rw [Real.le_sqrt (by positivity)] <;> nlinarith [mul_nonneg hTpos.le hlogn]
      linarith

end Cslib.MachineLearning.PolynomialWeights
