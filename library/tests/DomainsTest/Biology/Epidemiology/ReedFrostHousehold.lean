/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ReedFrostHousehold
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for Reed–Frost chain probabilities in size-biased households -/

namespace DomainsTest.Biology.Epidemiology.ReedFrostHousehold

open Finset
open Domains.Biology.Epidemiology.ReedFrostHousehold
open scoped NNReal unitInterval

/-! ### The escape probability and the generation sizes of a chain -/

-- The within-household parameter `ρ = log 3`, whose escape probability is `exp (-ρ) = 1/3`.
private noncomputable def logThree : ℝ≥0 := ⟨Real.log 3, Real.log_nonneg (by norm_num)⟩

private lemma exp_neg_logThree : Real.exp (-(logThree : ℝ)) = 1 / 3 := by
  rw [show (logThree : ℝ) = Real.log 3 from rfl, Real.exp_neg, Real.exp_log (by norm_num),
    one_div]

example : (escapeProb logThree : ℝ) = 1 / 3 := exp_neg_logThree

-- `ρ = 0`: no transmission, every susceptible escapes.
example : (escapeProb 0 : ℝ) = 1 := by simp

-- The generations of the chain `(1, 2, 0)`, and none before the first or after the last.
example : generation [1, 2, 0] 1 = 1 ∧ generation [1, 2, 0] 2 = 2 ∧ generation [1, 2, 0] 3 = 0 ∧
    generation [1, 2, 0] 0 = 0 ∧ generation [1, 2, 0] 4 = 0 := by decide

/-! ### Proposition 1 for a household of three, with `Q = 1/3` -/

-- The susceptibles left after generations `1, …, i` of a chain `c` in a household of `n`.
private def susceptibles (n : ℕ) (c : List ℕ) (i : ℕ) : ℕ :=
  n - ∑ j ∈ Icc 1 i, generation c j

private lemma susceptibles_succ (n : ℕ) (c : List ℕ) (i : ℕ) (hi : 1 ≤ i) :
    susceptibles n c (i + 1) = susceptibles n c i - generation c (i + 1) := by
  rw [susceptibles, susceptibles, sum_Icc_succ_top (by omega), Nat.sub_sub]

-- The witness model: every household has three members (`nmax = 3`, `k 3 = 1`), `Q = 1/3`.
private noncomputable def allThree : ℕ → ℝ := fun n => if n = 3 then 1 else 0

private lemma allThree_nonneg (n : ℕ) : 0 ≤ allThree n := by
  unfold allThree
  split_ifs <;> norm_num

private lemma allThree_sum : ∑ n ∈ Icc 1 3, allThree n = 1 := by
  rw [show (Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide]
  simp [allThree]

-- Proposition 1 of the theorem, with `Q = 1/3`, for the chain `c` of a household of `n ≥ 1`.
private lemma chain_eq (n : ℕ) (hn : 1 ≤ n) (c : List ℕ) (hc : c.length = n)
    (h1 : generation c 1 = 1)
    (hle : ∀ i, 1 ≤ i → i < n → generation c (i + 1) ≤ susceptibles n c i) :
    (householdChain (escapeProb logThree) n c).toReal =
      ∏ i ∈ Ico 1 n, ((susceptibles n c i).choose (generation c (i + 1)) : ℝ) *
        (1 - (1 / 3 : ℝ) ^ generation c i) ^ generation c (i + 1) *
        ((1 / 3 : ℝ) ^ generation c i) ^ (susceptibles n c i - generation c (i + 1)) := by
  have h := (reed_frost_household_chains 3 allThree (fun _ => logThree) allThree_nonneg
    allThree_sum).1 n hn (generation c) (susceptibles n c) h1
    (by simp [susceptibles, h1]) (fun i hi _ => susceptibles_succ n c i hi) hle
  rw [exp_neg_logThree] at h
  rw [← h]
  congr
  apply List.ext_getElem (by simp [hc])
  intro j hj _
  simp only [List.getElem_ofFn, generation]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hc ▸ hj : j < c.length)]

-- The four chains of a household of three, `(1, 0, 0)`, `(1, 1, 0)`, `(1, 1, 1)` and
-- `(1, 2, 0)`, have probabilities `1/9`, `4/27`, `8/27` and `4/9`.
private lemma chains_three : (householdChain (escapeProb logThree) 3 [1, 0, 0]).toReal = 1 / 9 ∧
    (householdChain (escapeProb logThree) 3 [1, 1, 0]).toReal = 4 / 27 ∧
    (householdChain (escapeProb logThree) 3 [1, 1, 1]).toReal = 8 / 27 ∧
    (householdChain (escapeProb logThree) 3 [1, 2, 0]).toReal = 4 / 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [chain_eq 3 (by norm_num) _ rfl (by decide) (by intro i _ _; interval_cases i <;> decide),
      show (Ico 1 3 : Finset ℕ) = {1, 2} by decide]
    simp [susceptibles, generation, show (Icc 1 2 : Finset ℕ) = {1, 2} by decide]
    norm_num

-- Those four probabilities sum to `1`, so every other chain has probability `0`.
example : ∑ c ∈ ({[1, 0, 0], [1, 1, 0], [1, 1, 1], [1, 2, 0]} : Finset (List ℕ)),
    (householdChain (escapeProb logThree) 3 c).toReal = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := chains_three
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton, h1,
    h2, h3, h4]
  norm_num

-- After an empty generation nobody is infected: the chain `(1, 0, 1)` has probability `0`.
example : (householdChain (escapeProb logThree) 3 [1, 0, 1]).toReal = 0 := by
  rw [chain_eq 3 (by norm_num) _ rfl (by decide) (by intro i _ _; interval_cases i <;> decide),
    show (Ico 1 3 : Finset ℕ) = {1, 2} by decide]
  simp [susceptibles, generation]

-- Without the bound `mᵢ₊₁ ≤ sᵢ`: three secondary cases among two susceptibles, `(1, 3, 0)`, have
-- probability `0`, and so does the product, through its factor `C(2, 3) = 0`.
example : (householdChain (escapeProb logThree) 3 [1, 3, 0]).toReal = 0 := by
  rw [show [1, 3, 0] = List.ofFn fun i : Fin 3 => generation [1, 3, 0] ((i : ℕ) + 1) by decide,
    householdChain_ofFn _ (by norm_num) _ (susceptibles 3 [1, 3, 0]) (by decide) (by decide)
      fun i hi _ => susceptibles_succ 3 _ i hi, show (Ico 1 3 : Finset ℕ) = {1, 2} by decide]
  simp [susceptibles, generation]

/-! ### Proposition 2 in a population of five -/

-- Five individuals in three households: individual `0` alone in household `0`, individuals
-- `1, 2` in household `1` and `3, 4` in household `2`.
private def house : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]

example : householdSizeOf house 0 = 1 ∧ householdSizeOf house 1 = 2 ∧
    householdSizeOf house 4 = 2 := by decide

example : (uniformIndividual 5 3).toReal = 1 / 5 := by
  rw [uniformIndividual_apply]
  norm_num

-- The fractions of households of each size: `k 1 = 1/3`, `k 2 = 2/3`.
private noncomputable def popFractions (n : ℕ) : ℝ := (#{h | #{i | house i = h} = n} : ℝ) / 3

private lemma popFractions_one : popFractions 1 = 1 / 3 := by
  rw [popFractions, show #{h | #{i | house i = h} = 1} = 1 by decide]
  norm_num

private lemma popFractions_two : popFractions 2 = 2 / 3 := by
  rw [popFractions, show #{h | #{i | house i = h} = 2} = 2 by decide]
  norm_num

private lemma popFractions_nonneg (n : ℕ) : 0 ≤ popFractions n := by
  unfold popFractions
  positivity

private lemma popFractions_sum : ∑ n ∈ Icc 1 2, popFractions n = 1 := by
  rw [show (Icc 1 2 : Finset ℕ) = {1, 2} by decide, sum_pair (by norm_num), popFractions_one,
    popFractions_two]
  norm_num

-- One in five individuals lives alone: the size-biased law is `(1/5, 4/5)`, not `(1/3, 2/3)`.
example : sizeBiased 2 popFractions 1 = 1 / 5 ∧ sizeBiased 2 popFractions 2 = 4 / 5 := by
  simp only [sizeBiased, show (Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    sum_pair (show (1 : ℕ) ≠ 2 by norm_num), popFractions_one, popFractions_two]
  norm_num

-- Proposition 2 for the population: the household of a uniformly random individual has one
-- member with probability `1/5`, and a newly infected household is the single-person one, with
-- the chain `(1)`, with probability `1/5`.
example : ((uniformIndividual 5).map (householdSizeOf house) 1).toReal = 1 / 5 ∧
    (newHouseholdState house (fun _ => logThree) (1, [1])).toReal = 1 / 5 := by
  obtain ⟨-, h2, -⟩ := reed_frost_household_chains 2 popFractions (fun _ => logThree)
    popFractions_nonneg popFractions_sum
  obtain ⟨hsize, hstate⟩ := h2 5 3 house fun n => rfl
  have hb : sizeBiased 2 popFractions 1 = 1 / 5 := by
    simp only [sizeBiased, show (Icc 1 2 : Finset ℕ) = {1, 2} by decide,
      sum_pair (show (1 : ℕ) ≠ 2 by norm_num), popFractions_one, popFractions_two]
    norm_num
  refine ⟨by rw [hsize, hb], ?_⟩
  rw [hstate, stateLaw, hb, householdChain_cons]
  simp [generationsLaw_zero]

-- The same probability, counted directly: one individual of five lives alone.
example : ((uniformIndividual 5).map (householdSizeOf house) 1).toReal = 1 / 5 := by
  rw [uniformIndividual_map_apply, show #{i | householdSizeOf house i = 1} = 1 by decide]
  norm_num

/-! ### The 2001 UK household sizes of the source -/

-- Fraser's household fractions `29%, 35%, 16%, 14%, 5%, 2%` for sizes `1, …, 6` sum to `101%`;
-- normalised, the mean household has `240/101 ≈ 2.38` members, and the household of a uniformly
-- random individual has `367/120 ≈ 3.06` members on average.
private noncomputable def ukFractions : ℕ → ℝ
  | 1 => 29 / 101
  | 2 => 35 / 101
  | 3 => 16 / 101
  | 4 => 14 / 101
  | 5 => 5 / 101
  | 6 => 2 / 101
  | _ => 0

private lemma icc_one_six : (Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by decide

example : ∑ n ∈ Icc 1 6, ukFractions n = 1 ∧ ∑ n ∈ Icc 1 6, n * ukFractions n = 240 / 101 ∧
    ∑ n ∈ Icc 1 6, n * sizeBiased 6 ukFractions n = 367 / 120 := by
  simp only [sizeBiased, icc_one_six]
  simp [ukFractions]
  norm_num

/-! ### Generation means in households of one and two members -/

-- Half the households have one member and half two; `Q = 1/3`.
private noncomputable def halfHalf : ℕ → ℝ := fun n => if n = 1 ∨ n = 2 then 1 / 2 else 0

private lemma halfHalf_nonneg (n : ℕ) : 0 ≤ halfHalf n := by
  unfold halfHalf
  split_ifs <;> norm_num

private lemma halfHalf_sum : ∑ n ∈ Icc 1 2, halfHalf n = 1 := by
  rw [show (Icc 1 2 : Finset ℕ) = {1, 2} by decide]
  simp [halfHalf]
  norm_num

-- `μ₂ = k̃ 2 Pr((1, 1) | 2) = (2/3) (2/3) = 4/9`: only the chain `(1, 1)` of a household of two
-- has a second generation.
private lemma generationMean_two : generationMean 2 halfHalf (fun _ => logThree) 2 = 4 / 9 := by
  rw [generationMean, tsum_eq_single (2, [1, 1])]
  · rw [stateLaw, chain_eq 2 (by norm_num) _ rfl (by decide)
      (by intro i _ _; interval_cases i; decide)]
    simp only [sizeBiased, show (Icc 1 2 : Finset ℕ) = {1, 2} by decide,
      show (Ico 1 2 : Finset ℕ) = {1} by decide]
    simp [halfHalf, susceptibles, generation]
    norm_num
  · rintro ⟨n, c⟩ hX
    by_cases h : stateLaw 2 halfHalf (fun _ => logThree) (n, c) = 0
    · simp [h]
    · obtain ⟨hn, hc⟩ := stateLaw_ne_zero _ h
      obtain ⟨⟨l, rfl⟩, hlen, hsum⟩ := householdChain_support _ (mem_Icc.1 hn).1 _ hc
      obtain ⟨hn1, hn2⟩ := mem_Icc.1 hn
      interval_cases n
      · obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        simp [generation]
      · obtain ⟨j, rfl⟩ : ∃ j, l = [j] := List.length_eq_one_iff.1 (by simpa using hlen)
        have hj : j ≤ 1 := by simp at hsum; omega
        interval_cases j
        · simp [generation]
        · exact absurd rfl hX

-- The theorem's `μ₁ = 1` and `μ₃ = 0`, and the mean household outbreak size `μ₁ + μ₂ = 13/9`.
example : generationMean 2 halfHalf (fun _ => logThree) 1 = 1 ∧
    generationMean 2 halfHalf (fun _ => logThree) 3 = 0 ∧
    HasSum (stateLaw 2 halfHalf fun _ => logThree) 1 ∧
    ∑' X : ℕ × List ℕ, (X.2.sum : ℝ) * stateLaw 2 halfHalf (fun _ => logThree) X = 13 / 9 := by
  obtain ⟨-, -, -, hf, h1, h3, hμ⟩ := reed_frost_household_chains 2 halfHalf (fun _ => logThree)
    halfHalf_nonneg halfHalf_sum
  refine ⟨h1, h3 3 (by norm_num), hf, ?_⟩
  rw [← hμ, show (Icc 1 2 : Finset ℕ) = {1, 2} by decide, sum_pair (by norm_num), h1,
    generationMean_two]
  norm_num

end DomainsTest.Biology.Epidemiology.ReedFrostHousehold
