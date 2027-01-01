/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.MajorityVoteAmplification
import Mathlib.Tactic

/-!
# Tests for majority-vote amplification

* With votes right with probability at least $2/3$, the bound is $(8/9)^r$.
* $40$ such votes fail to give a strict right majority with probability at most $1/10$.
* Two trials of probability $1/3$: at least one succeeds with probability $5/9$, below $8/9$.
* $2r$ independent votes wrong with probabilities $1/3$, $1/4$, $1/3$, $1/4$, … (all at most $1/3$)
  have at least $r$ wrong votes with probability at most $(8/9)^r$.
* $40$ pairwise independent votes, each true with probability at least $2/3$, have at most $20$
  true with probability at most $9/40$.

The first two examples assume a finite set $\Omega$ and a subset $G$ with $|G| \ge (2/3)|\Omega|$,
the example with unequal error probabilities $2r$ measurable independent events on a measurable
space, and the last $40$ measurable pairwise independent Boolean votes on a probability space.
-/

namespace MathlibExtTest.Probability.Concentration.MajorityVoteAmplification

open Finset ProbabilityTheory MathlibExt.Probability.Concentration.MajorityVoteAmplification

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- With votes right with probability at least $2/3$, the bound is $(8/9)^r$. -/
example (G : Finset Ω) (hG : (2 / 3 : ℝ) * Fintype.card Ω ≤ #G) (r : ℕ) :
    (#{x : Fin (2 * r) → Ω | #{j | x j ∈ G} ≤ r} : ℝ) / (Fintype.card Ω : ℝ) ^ (2 * r) ≤
      (8 / 9) ^ r := by
  have h := card_filter_card_mem_le_div_le G (ε := 1 / 3) (by norm_num; linarith) (by norm_num)
    (by norm_num) r
  norm_num at h
  exact h

/-- $40$ votes right with probability at least $2/3$ fail to give a strict right majority with
probability at most $1/10$. -/
example (G : Finset Ω) (hG : (2 / 3 : ℝ) * Fintype.card Ω ≤ #G) :
    (#{x : Fin (2 * 20) → Ω | #{j | x j ∈ G} ≤ 20} : ℝ) / (Fintype.card Ω : ℝ) ^ (2 * 20) ≤
      1 / 10 := by
  have h := card_filter_card_mem_le_div_le G (ε := 1 / 3) (by norm_num; linarith) (by norm_num)
    (by norm_num) 20
  refine h.trans ?_
  norm_num

/-- Two trials of probability $1/3$: at least one succeeds with probability $5/9$, below $8/9$. -/
example : binomTail 2 1 (1 / 3) = 5 / 9 ∧ binomTail (2 * 1) 1 (1 / 3) ≤ 8 / 9 := by
  constructor
  · simp [binomTail, Finset.sum_Icc_succ_top]
    norm_num
  · have h := binomTail_two_mul_le 1 (ε := 1 / 3) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h

/-- $2r$ independent votes wrong with probabilities $1/3$, $1/4$, $1/3$, $1/4$, … have at least $r$
wrong votes with probability at most $(8/9)^r$. -/
example {Ω' : Type*} {mΩ : MeasurableSpace Ω'} {P : MeasureTheory.Measure Ω'} {r : ℕ}
    {E : Fin (2 * r) → Set Ω'} (hE : ∀ i, MeasurableSet (E i)) (hind : iIndepSet E P)
    (hp : ∀ i, P.real (E i) = if i.val % 2 = 0 then 1 / 3 else 1 / 4) :
    P.real {ω | r ≤ {i | ω ∈ E i}.ncard} ≤ (8 / 9) ^ r := by
  have h := measureReal_le_ncard_le hE hind (ε := 1 / 3) (by norm_num) (by norm_num) fun i => by
    rw [hp i]
    split_ifs <;> norm_num
  norm_num at h
  exact h

/-- $40$ pairwise independent votes, each true with probability at least $2/3$, have at most $20$
true with probability at most $9/40$. -/
example {Ω' : Type*} {mΩ : MeasurableSpace Ω'} {P : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsProbabilityMeasure P] {V : Fin 40 → Ω' → Bool} (hV : ∀ i, Measurable (V i))
    (hind : Pairwise fun i j => IndepFun (V i) (V j) P)
    (hgood : ∀ i, 2 / 3 ≤ P.real {ω | V i ω = true}) :
    P.real {ω | (#{i | V i ω = true} : ℝ) ≤ 20} ≤ 9 / 40 := by
  have h := measureReal_card_true_le_half_le (by norm_num) hV hind (ε := 1 / 6) (by norm_num)
    fun i => by have := hgood i; linarith
  have e : ((40 : ℕ) : ℝ) / 2 = 20 := by norm_num
  have e2 : (1 : ℝ) / (4 * (1 / 6) ^ 2 * ((40 : ℕ) : ℝ)) = 9 / 40 := by norm_num
  rw [e, e2] at h
  exact h

end MathlibExtTest.Probability.Concentration.MajorityVoteAmplification
