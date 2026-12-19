/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

/-! # Tests for shared-tree indicators and their normalization -/

public section

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.DetectableIBD

-- Adding left and right can cross the inclusive threshold when neither side alone reaches it.
/-- The inclusive width threshold distinguishes the two events. -/
theorem inclusive_spanning_not_right : ¬ Extent.right.detects 3 1 2 ∧
    Extent.spanning.detects 3 1 2 := by
  norm_num [Extent.detects]

example {n : ℕ} (s : LineagePair n) (N : ℝ) (ω : Outcome n) (e : Extent) :
    hit e N 0 s ω = 1 := by cases e <;> simp [hit, Extent.detects]

example (ω : Outcome 1) : detectableRate .right 1 1 ω = 0 := by
  simp [detectableRate, Fintype.expect_eq_sum_div_card]

private def pair01 : LineagePair 3 := ⟨{0, 1}, by decide⟩
private def pair02 : LineagePair 3 := ⟨{0, 2}, by decide⟩
private def leaf0 : KingmanBranch 3 := ⟨⟨3, by decide⟩, 0⟩

private theorem first_branch_both (h : RankedHistory 3) :
    leaf0 ∈ pairPath h pair01.val ∧ leaf0 ∈ pairPath h pair02.val := by
  simp [pairPath, pair01, pair02, branchBlock, leaf0, blocksAfter, List.finRange_succ]

-- A single short right clock on leaf zero prevents both hits, for any merger history.
example (ω : Outcome 3) (ht : 0 < (kingmanBranchLength 3 ω.1.1 leaf0 : ℝ))
    (hs : ENNReal.ofReal (ω.2 (true, leaf0) / (kingmanBranchLength 3 ω.1.1 leaf0 : ℝ)) < 1) :
    hit .right 1 1 pair01 ω = 0 ∧ hit .right 1 1 pair02 ω = 0 := by
  obtain ⟨ha, hb⟩ := first_branch_both ω.1.2
  constructor
  · exact hit_right_eq_zero_of_branch ha (by simpa only [one_mul] using ht)
      (by simpa only [one_mul, ENNReal.ofReal_one] using hs)
  · exact hit_right_eq_zero_of_branch hb (by simpa only [one_mul] using ht)
      (by simpa only [one_mul, ENNReal.ofReal_one] using hs)

-- Two blocks of two give two disjoint pairs, not a repeated pair on the pooled tree.
example : (blockPair (ℓ := 2) 0 (⟨{0, 1}, by decide⟩ : LineagePair 2)).val ∩
    (blockPair (ℓ := 2) 1 (⟨{0, 1}, by decide⟩ : LineagePair 2)).val = ∅ := by decide

-- At two leaves the whole path reads clocks with unit exposure. Right reach is exactly two;
-- left reach is one, so a threshold of three holds for the spanning event but not the right.
private def twoPair : LineagePair 2 := ⟨{0, 1}, by decide⟩
private def twoBranch : KingmanBranch 2 := ⟨⟨2, by decide⟩, 0⟩
private def marked (h : RankedHistory 2) : Outcome 2 :=
  ((fun _ => 1, h), fun u => if u.1 then 2 else 1)

private theorem marked_reach (h : RankedHistory 2) (side : Bool) :
    reach 1 twoPair side (marked h) = if side then 2 else 1 := by
  have hb : twoBranch ∈ pairPath h twoPair.val := by
    simp [pairPath, twoPair, twoBranch, branchBlock, blocksAfter, List.finRange_succ]
  apply le_antisymm
  · unfold reach
    apply iInf_le_of_le twoBranch
    cases side <;> norm_num [marked, kingmanBranchLength, hb]
  · apply le_iInf
    intro b
    by_cases hb' : b ∈ pairPath h twoPair.val <;> cases side <;>
      norm_num [marked, kingmanBranchLength, hb']

example (h : RankedHistory 2) :
    hit .spanning 1 3 twoPair (marked h) = 1 ∧ hit .right 1 3 twoPair (marked h) = 0 := by
  norm_num [hit, Extent.detects, marked_reach]

example : min (2 - (1 : ℝ)) (1 - 1) = 0 ∧ min (2 - (2 : ℝ)) (2 - 1) = 0 ∧
    min (2 - (3/2 : ℝ)) (3/2 - 1) = 1/2 := by norm_num


-- Exact arithmetic at the two scaling ratios: the square and cube are over different types.
private theorem scaling_ratios (k : ℕ) :
    (((k : ℝ) + 1) ^ 3 * 1 / (((k + 1) ^ 2 : ℕ) : ℝ) ^ 2 = 1 / (k + 1 : ℝ)) ∧
    ((((k + 1) ^ 2 : ℕ) : ℝ) / (((k : ℝ) + 1) ^ 3 * 1) = 1 / (k + 1 : ℝ)) := by
  push_cast
  have h : (k : ℝ) + 1 ≠ 0 := by positivity
  constructor <;> field_simp

/-- A concrete triangular array of scales: `(k+1)²` sampled haploid copies, `(k+1)³`
generations per coalescent unit, and threshold one Morgan. Both ratios are `1/(k+1)`. -/
public theorem square_cube_regime :
    Regime (fun k => (k + 1) ^ 2) (fun k => ((k : ℝ) + 1) ^ 3) (fun _ => 1) where
  population_pos k := by positivity
  threshold_pos _ := one_pos
  sample_increases := (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (Filter.tendsto_add_atTop_nat 1)
  scaled_increases := by
    simp only [mul_one]
    exact (Filter.tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  many_pairs := by
    simp_rw [(scaling_ratios _).1]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  sparse_sample := by
    simp_rw [(scaling_ratios _).2]
    exact tendsto_one_div_add_atTop_nhds_zero_nat

-- Consume both vanishing-ratio fields of that actual witness, with the natural sample-size
-- casts still present in the assertion.
example : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 3 / (((k + 1) ^ 2 : ℕ) : ℝ) ^ 2)
    Filter.atTop (nhds 0) ∧ Filter.Tendsto
      (fun k : ℕ => (((k + 1) ^ 2 : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 3) Filter.atTop (nhds 0) := by
  exact ⟨by simpa using square_cube_regime.many_pairs,
    by simpa using square_cube_regime.sparse_sample⟩

-- In particular, the actual array eventually has fewer than one sampled copy per ten units
-- of scaled population. This uses the witness, not an assumed limit or a one-row check.
example : ∀ᶠ k : ℕ in Filter.atTop,
    (((k + 1) ^ 2 : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 3 < 1 / 10 := by
  simpa only [mul_one] using square_cube_regime.sparse_sample.eventually_lt_const
    (show (0 : ℝ) < 1 / 10 by norm_num)

end DomainsTest.Biology.PopulationGenetics.Coalescent.DetectableIBD
