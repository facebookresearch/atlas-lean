/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.VotersWhoSeeEarlierVotes

/-!
# Tests for voters who see the earlier votes

With signals right with probability $3/5$, voters $1$ to $5$ are right with probabilities $3/5$,
$3/5$, $81/125$, $81/125$ and $2097/3125$, below the limit $9/13$, which is below the majority
$M_7 = 0.7102$ of seven independent votes; the majority of three votes of the sequence is right
with probability $81/125$, the same as the majority $M_3$ of three independent votes. At
$p = 1/2$ every voter is right with probability $1/2$, and at $p = 1$ with probability $1$.
The majority of five independent votes is below the limit at $p = 7/10$ and above it at
$p = 4/5$. Two votes true are copied by every later voter, and at a lead of $1$ against the own
signal the two labels have equal weights. With no voter the lead is $0$.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.SocialChoice.VotersWhoSeeEarlierVotes

open Finset Filter Topology MathlibExt.GameTheory.SocialChoice.VotersWhoSeeEarlierVotes
open ProbabilityTheory (binomTail)

/-- Voter $1$ is right with probability $3/5$ at $p = 3/5$. -/
example : ∑ s : Fin 1 → Bool with (votesOf (List.ofFn s)).getLast? = some true,
    signalWeight (3 / 5) true s = 3 / 5 := by
  rw [(sum_signalWeight_vote (3 / 5)).1 0]
  norm_num

/-- Voter $2$ is right with probability $3/5$ at $p = 3/5$. -/
example : ∑ s : Fin 2 → Bool with (votesOf (List.ofFn s)).getLast? = some true,
    signalWeight (3 / 5) true s = 3 / 5 := by
  rw [(sum_signalWeight_vote (3 / 5)).1 1]
  norm_num

/-- Voter $3$ is right with probability $81/125$ at $p = 3/5$. -/
example : ∑ s : Fin 3 → Bool with (votesOf (List.ofFn s)).getLast? = some true,
    signalWeight (3 / 5) true s = 81 / 125 := by
  rw [(sum_signalWeight_vote (3 / 5)).1 2]
  norm_num

/-- Voter $4$ is right with probability $81/125$ at $p = 3/5$. -/
example : ∑ s : Fin 4 → Bool with (votesOf (List.ofFn s)).getLast? = some true,
    signalWeight (3 / 5) true s = 81 / 125 := by
  rw [(sum_signalWeight_vote (3 / 5)).1 3]
  norm_num

/-- Voter $5$ is right with probability $2097/3125$ at $p = 3/5$. -/
example : ∑ s : Fin 5 → Bool with (votesOf (List.ofFn s)).getLast? = some true,
    signalWeight (3 / 5) true s = 2097 / 3125 := by
  rw [(sum_signalWeight_vote (3 / 5)).1 4]
  norm_num

/-- At $p = 3/5$ every voter is right with probability below $9/13$, and $9/13 < 1$. -/
example (j : ℕ) : ∑ s : Fin (j + 1) → Bool with (votesOf (List.ofFn s)).getLast? = some true,
    signalWeight (3 / 5) true s < 9 / 13 := by
  have h := ((sum_signalWeight_vote (3 / 5)).2.1 (by norm_num) (by norm_num)).1 j
  norm_num at h ⊢
  exact h

/-- At $p = 3/5$ the probability that the last voter is right tends to $9/13$. -/
example : Tendsto (fun j : ℕ => ∑ s : Fin (j + 1) → Bool with
    (votesOf (List.ofFn s)).getLast? = some true, signalWeight (3 / 5) true s) atTop
    (𝓝 (9 / 13)) := by
  have h := (sum_signalWeight_vote (3 / 5)).2.2 (by norm_num [abs_of_pos])
  norm_num at h ⊢
  exact h

/-- At $p = 1/2$ every voter is right with probability $1/2$. -/
example (j : ℕ) : ∑ s : Fin (j + 1) → Bool with (votesOf (List.ofFn s)).getLast? = some true,
    signalWeight (1 / 2) true s = 1 / 2 := by
  rw [(sum_signalWeight_vote (1 / 2)).1 j]
  norm_num

/-- At $p = 1$ every voter is right with probability $1$. -/
example (j : ℕ) : ∑ s : Fin (j + 1) → Bool with (votesOf (List.ofFn s)).getLast? = some true,
    signalWeight 1 true s = 1 := by
  rw [(sum_signalWeight_vote 1).1 j]
  norm_num

/-- After two voters at $p = 3/5$ the lead is $2$ with probability $9/25$, $-2$ with probability
$4/25$ and $0$ with probability $12/25$. -/
example : ∑ s : Fin (2 * 1) → Bool with leadOf (List.ofFn s) = 2, signalWeight (3 / 5) true s =
      9 / 25 ∧
    ∑ s : Fin (2 * 1) → Bool with leadOf (List.ofFn s) = -2, signalWeight (3 / 5) true s =
      4 / 25 ∧
    ∑ s : Fin (2 * 1) → Bool with leadOf (List.ofFn s) = 0, signalWeight (3 / 5) true s =
      12 / 25 := by
  obtain ⟨h1, h2, h3⟩ := sum_signalWeight_lead (3 / 5) 1
  refine ⟨h1.trans (by norm_num), h2.trans (by norm_num), h3.trans (by norm_num)⟩

/-- With no voter the lead is $0$ with weight $1$, for every real $p$. -/
example (p : ℝ) : ∑ s : Fin (2 * 0) → Bool with leadOf (List.ofFn s) = 0,
    signalWeight p true s = 1 := by
  rw [(sum_signalWeight_lead p 0).2.2]
  norm_num

/-- Two votes true are copied by every later voter. -/
example : votesOf ([true, true] ++ [false, false, false]) =
    votesOf [true, true] ++ [true, true, true] :=
  (votesOf_copy [true, true] [false, false, false]).2.1 (by decide)

/-- The votes of the signals true, false, false: the last voter follows the own signal. -/
example : votesOf [true, false, false] = [true, false, false] := by decide

/-- At a lead of $1$ against the own signal the two labels have equal weights. -/
example (p : ℝ) : jointWeight p true [true] false = jointWeight p false [true] false :=
  (jointWeight_voteOf p [true] false).2 (Or.inl ⟨by decide, rfl⟩)

/-- At $p = 3/5$, after the votes true, true and the own signal false, the vote true is at least as
probable as the vote false. -/
example : jointWeight (3 / 5) (!voteOf [true, true] false) [true, true] false ≤
    jointWeight (3 / 5) (voteOf [true, true] false) [true, true] false :=
  (jointWeight_voteOf (3 / 5) [true, true] false).1 (by norm_num) (by norm_num)

/-- For three votes the majority is the last vote. -/
example : 3 < 2 * (votesOf [true, false, false]).count true ↔
    (votesOf [true, false, false]).getLast? = some true :=
  (majority_votesOf 0).1 [true, false, false] (by decide)

/-- At $p = 3/5$ the majority of three votes of the sequence is right with probability $81/125$,
the same as the majority of three independent votes. -/
example : ∑ s : Fin (2 * 1 + 1) → Bool with 2 * 1 + 1 < 2 * (votesOf (List.ofFn s)).count true,
      signalWeight (3 / 5) true s = 81 / 125 ∧ binomTail 3 2 (3 / 5) = 81 / 125 := by
  refine ⟨((majority_votesOf (3 / 5)).2.1 1).trans (by norm_num), ?_⟩
  simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  norm_num

/-- At $p = 3/5$ the majority of any odd number of votes of the sequence is right less often than
the majority of seven independent votes, $M_7 = 11097/15625$. -/
example (k : ℕ) : ∑ s : Fin (2 * k + 1) → Bool with
      2 * k + 1 < 2 * (votesOf (List.ofFn s)).count true, signalWeight (3 / 5) true s <
      11097 / 15625 := by
  have h7 : binomTail 7 4 (3 / 5) = 11097 / 15625 := by
    simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]
    norm_num
  rw [← h7]
  exact (majority_votesOf (3 / 5)).2.2 (by norm_num) (by norm_num) k

/-- At $p = 7/10$ the majority of five independent votes is right less often than the limit
$49/58$, and at $p = 4/5$ more often than the limit $16/17$. -/
example : binomTail 5 3 (7 / 10) < (7 / 10) ^ 2 / ((7 / 10) ^ 2 + (1 - 7 / 10) ^ 2) ∧
    (4 / 5) ^ 2 / ((4 / 5) ^ 2 + (1 - 4 / 5) ^ 2) < binomTail 5 3 (4 / 5) := by
  constructor
  · simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]
    norm_num
  · exact ((binomTail_majority_herd (4 / 5)).2.2.2.2 (by norm_num) (by norm_num)).2.2.1.2
      (by norm_num)

/-- With no voter the lead and the votes are empty. -/
example : leadOf [] = 0 ∧ votesOf [] = [] := ⟨rfl, rfl⟩

end MathlibExtTest.GameTheory.SocialChoice.VotersWhoSeeEarlierVotes
