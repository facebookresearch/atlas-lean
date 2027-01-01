/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace MathlibExt.GameTheory.PerfectExpertPrediction

open Finset

/-- **Probability of following the majority of surviving experts.** If a fraction $x$ of the
experts who have made no mistakes predict the majority outcome, follow it with probability
$1+\log_4 x$, where $1/2\le x\le1$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.1, Theorem 18.1.4, p. 314.
The formula in the book is for a majority share between one half and one. Its extension as a
real-valued function on every real input is a convention here. -/
noncomputable def majorityProb (x : ℝ) : ℝ := 1 + Real.logb 4 x

private theorem logHalf : Real.logb 4 (1 / 2) = -(1 / 2 : ℝ) := by
  have h := Real.logb_pow 4 2 2
  norm_num [Real.logb_self_eq_one] at h
  rw [one_div, Real.logb_inv]; linarith

private theorem valid {x : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 1) :
    majorityProb x ∈ Set.Icc (1 / 2) 1 := by
  have h₁ := Real.logb_le_logb_of_le (b := 4) (by norm_num) (by norm_num : 0 < (1 / 2 : ℝ)) hx
  have h₂ := Real.logb_le_logb_of_le (b := 4) (by norm_num) (by linarith : 0 < x) hx'
  rw [logHalf] at h₁; rw [Real.logb_one] at h₂
  constructor <;> unfold majorityProb <;> linarith

-- m experts were right and d wrong. Positive ties give error 1/2; for m = d = 0
-- the error is defined as zero. The next bound assumes m > 0.

private noncomputable def roundError (m d : ℕ) : ℝ :=
  if d ≤ m then 1 - majorityProb ((m : ℝ) / (m + d)) else majorityProb ((d : ℝ) / (m + d))

private theorem round_bound (m d : ℕ) (hm : 0 < m) :
    roundError m d + Real.logb 4 m ≤ Real.logb 4 ((m : ℝ) + d) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : (0 : ℝ) ≤ d := by positivity
  have hs : (0 : ℝ) < m + d := by positivity
  unfold roundError majorityProb
  split_ifs with h
  · rw [Real.logb_div hp.ne' hs.ne']; linarith
  · have dp : (0 : ℝ) < d := by exact_mod_cast lt_trans hm (lt_of_not_ge h)
    rw [Real.logb_div dp.ne' hs.ne']
    have hprod : (4 : ℝ) * ((m : ℝ) * d) ≤ ((m : ℝ) + d) ^ 2 := by
      nlinarith [sq_nonneg ((m : ℝ) - d)]
    have hlog := Real.logb_le_logb_of_le (b := 4) (by norm_num) (by positivity) hprod
    rw [Real.logb_mul (by norm_num) (mul_pos hp dp).ne', Real.logb_mul hp.ne' dp.ne',
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    norm_num at hlog
    linarith

/-- **Expected mistakes of the randomized leader-majority predictor.** Start with finitely many
experts. For the expected-mistake interpretation, assume at least one expert survives before
each round, as when there is a perfect expert. With no survivors the recursion contributes zero
by convention. On each binary round, keep the experts that have always been right. Follow
their majority with probability $1+\log_4 x$, where $x$ is its fraction among these experts. The
expected number of mistakes is the sum of the one-round error probabilities; a tie gives
probability $1/2$ to each answer. The input is the starting set of experts and a list of advice
tables and realized outcomes.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.1, “Third approach” and Theorem 18.1.4, pp. 313–314,
for histories with at least one perfect expert.
The book describes the binary rule; the recursion for this particular finite list and
arbitrary initial survivor set is defined here. -/
@[no_expose] noncomputable def expectedErrors {E : Type*} (leaders : Finset E) :
    List ((E → Bool) × Bool) → ℝ
  | [] => 0
  | (vote, truth) :: tail =>
    let next := leaders.filter fun e => vote e = truth
    roundError next.card (leaders.card - next.card) + expectedErrors next tail

private theorem from_leaders {E : Type*} (L : Finset E) (xs : List ((E → Bool) × Bool))
    (expert : ∃ e ∈ L, ∀ r ∈ xs, r.1 e = r.2) : expectedErrors L xs ≤ Real.logb 4 L.card := by
  induction xs generalizing L with
  | nil =>
    rcases expert with ⟨e, he, _⟩
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Finset.card_pos.mpr ⟨e, he⟩)
  | cons r tail ih =>
    obtain ⟨e, he, hall⟩ := expert
    let K := L.filter fun i => r.1 i = r.2
    have hk : e ∈ K := mem_filter.mpr ⟨he, hall r (List.mem_cons_self ..)⟩
    have hcard : K.card ≤ L.card := card_le_card (filter_subset ..)
    have hsum : K.card + (L.card - K.card) = L.card := by omega
    have step := round_bound K.card (L.card - K.card) (card_pos.mpr ⟨e, hk⟩)
    rw [← Nat.cast_add, hsum] at step
    change roundError K.card (L.card - K.card) + expectedErrors K tail ≤ _
    have tailBound := ih K ⟨e, hk, fun a ha => hall a (List.mem_cons_of_mem r ha)⟩
    linarith

/-- **Perfect-expert mistake bound.** With $n$ experts, at least one of whom predicts every
outcome correctly, the randomized leader-majority algorithm makes at most $\log_4 n$ mistakes
in expectation over any finite horizon. Its majority-following probability stays in $[1/2,1]$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.1, Theorem 18.1.4, p. 314.
The book states the base-four expected mistake guarantee with a perfect expert. Its list
formulation and separate probability-range check are verified here. -/
theorem expectedErrors_le_log_four {n : ℕ} (xs : List ((Fin n → Bool) × Bool))
    (perfect : ∃ e, ∀ r ∈ xs, r.1 e = r.2) :
    expectedErrors univ xs ≤ Real.logb 4 n ∧
      ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, majorityProb x ∈ Set.Icc (1 / 2) 1 := by
  obtain ⟨e, he⟩ := perfect
  exact ⟨by simpa using from_leaders univ xs ⟨e, mem_univ e, he⟩, fun _ h => valid h.1 h.2⟩

end MathlibExt.GameTheory.PerfectExpertPrediction
