/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Extremal finite lotteries with prescribed first and second moments -/

@[expose] public noncomputable section
namespace MathlibExt.Probability.SecondMomentSuccess

open Finset

/-- **Finite lottery realizing a success probability and two moments.** Each listed atom has a
positive payout and a nonnegative probability. Their masses sum to $p≤1$; the unlisted mass
$1-p$ pays zero. The other two parameters are the unconditional first and second moments.
Zero-probability atoms are allowed and impose no restrictions on equality cases.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma B.1.1, p. 342, bounds the probability of a
positive payoff in terms of two moments. This finite realization convention is defined here. -/
def Realizes (p μ ν : ℝ) (n : ℕ) (w x : Fin n → ℝ) : Prop :=
  p ≤ 1 ∧ (∀ i, 0 ≤ w i ∧ 0 < x i) ∧ (∑ i, w i) = p ∧
    (∑ i, w i * x i) = μ ∧ (∑ i, w i * (x i) ^ 2) = ν

/-- **Exact second-moment deficit and equality cases.** For a finite nonnegative lottery with
positive success mass $p$ and first two moments $μ,ν$, the deficit $pν-μ²$ is $p$ times the
weighted sum of squared deviations of successful payouts from $μ/p$. In particular the usual
moment bound is tight exactly when all positive-mass winning atoms pay the same amount.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma B.1.1, p. 342, states the second-moment
inequality. The finite deficit identity and complete equality criterion are proved here. -/
theorem deficit {p μ ν : ℝ} {n : ℕ} {w x : Fin n → ℝ} (h : Realizes p μ ν n w x)
    (hp : 0 < p) :
    p * ν - μ ^ 2 = p * (∑ i, w i * (x i - μ / p) ^ 2) ∧ μ ^ 2 ≤ p * ν ∧
    (μ ^ 2=p * ν ↔ ∀ i, 0 < w i → x i = μ / p) := by
  obtain ⟨_, hn, hp0, hm, hs⟩ := h
  let c := μ / p
  have idn : ∑ i, w i * (x i - c) ^ 2 = ν - 2 * c * μ + c ^ 2 * p := by
    calc
      _ = ∑ i, (w i * (x i) ^ 2 - 2 * c * (w i * x i) + c ^ 2 * w i) := by
        apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib,← mul_sum,← mul_sum, hp0, hm, hs]
  have e : p * ν - μ ^ 2 = p * (∑ i, w i * (x i - c) ^ 2) := by
    rw [idn]; dsimp [c]; field_simp; ring
  have nn (i : Fin n) : 0 ≤ w i * (x i - c) ^ 2 := mul_nonneg (hn i).1 (sq_nonneg _)
  have z := mul_nonneg hp.le (sum_nonneg (s := univ) fun i _ => nn i)
  refine ⟨e, by linarith, ?_⟩
  constructor
  · intro eq i hwi
    have k : (∑ i, w i * (x i - c) ^ 2) = 0 := by
      have : p * (∑ i, w i * (x i - c) ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hp.ne'
    have le := single_le_sum (fun i _ => nn i) (mem_univ i); rw [k] at le
    have sq : (x i - c) ^ 2 = 0 :=
      (mul_eq_zero.mp (le_antisymm le (nn i))).resolve_left hwi.ne'
    apply sub_eq_zero.mp; simpa using sq
  · intro flat
    have k : (∑ i, w i * (x i - c) ^ 2) = 0 := by
      apply sum_eq_zero; intro i _; rcases (hn i).1.eq_or_lt with hi|hi
      · rw [← hi, zero_mul]
      · change w i * (x i - μ / p) ^ 2 = 0; rw [flat i hi]; ring
    rw [k, mul_zero] at e; linarith

/-- **Least possible success mass and worst repeated failure.** Fix a positive mean $μ$ and a
second moment $ν≥μ²$. Among finite nonnegative lotteries with these moments, the least success
probability is $μ²/ν$. It is attained by a single successful atom paying $ν/μ$, with the
remaining probability assigned to zero. Consequently the largest probability that all $k$
independent trials fail, written as the product $(1-p)^k$, equals $(1-μ²/ν)^k$, including $k=0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma B.1.1, p. 342, states a lower bound for one
trial. The extremizers for all feasible moment pairs and the repetition bound are proved here. -/
theorem envelope {μ ν : ℝ} (hm : 0 < μ) (hv : μ ^ 2 ≤ ν) (k : ℕ) :
    let P := {p : ℝ | ∃ n w x, Realizes p μ ν n w x}
    IsLeast P (μ ^ 2 / ν) ∧ IsGreatest ((fun p : ℝ => (1 - p) ^ k) '' P) ((1 - μ ^ 2 / ν) ^ k) := by
  intro P
  have hν : 0 < ν := (sq_pos_of_pos hm).trans_le hv
  have att : μ ^ 2 / ν ∈ P := by
    refine ⟨1, fun _ => μ ^ 2 / ν, fun _ => ν / μ, (div_le_one hν).2 hv, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨by positivity, div_pos hν hm⟩
    · simp
    · simp; field_simp
    · simp; field_simp
  have least (p : ℝ) (h : p ∈ P) : μ ^ 2 / ν ≤ p := by
    obtain ⟨n, w, x, hw⟩ := h
    have hp : 0 < p := by
      by_contra! h'; obtain ⟨_, pos, mass, mean, _⟩ := hw
      have z (i : Fin n) : w i = 0 := by
        have le := single_le_sum (fun j _ => (pos j).1) (mem_univ i); rw [mass] at le
        exact le_antisymm (le.trans h') (pos i).1
      simp [z] at mean; linarith
    exact (div_le_iff₀ hν).2 (deficit hw hp).2.1
  refine ⟨⟨att, least⟩,⟨⟨_, att, rfl⟩, ?_⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨n, w, x, hw⟩ := hp
  exact pow_le_pow_left₀ (sub_nonneg.mpr hw.1) (sub_le_sub_left (least p ⟨n, w, x, hw⟩) 1) k

end MathlibExt.Probability.SecondMomentSuccess
