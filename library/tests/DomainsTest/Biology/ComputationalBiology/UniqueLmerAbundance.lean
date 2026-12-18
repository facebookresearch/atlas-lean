/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.UniqueLmerAbundance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for abundance estimation from unique `L`-mers

The reference collection has three genomes over the letters `0, 1, 2`:
`[0, 0, 0, 1]`, `[1, 1, 0]` and `[2, 1, 0, 1, 1]`. For `L = 2` the first has the `2`-mers
`00, 00, 01`, of which both copies of `00` are unique, so `q = 2/3` (counting distinct words
would give `1/2`); the second has `11, 10`, neither unique, so `q = 0`; the third has
`21, 10, 01, 11`, of which only `21` is unique, so `q = 1/4`. The sample holds the first and the
third genome (indices `0` and `2`) with abundances `1/3, 2/3`; with `3` and `4` offsets the
normalizing constant is `11/3`, the unnormalized abundances are `3/11, 8/11`, and every offset
of the two genomes carries the mass `1/11` or `2/11`. The four reads at offsets `0, 1` of the
first genome and `0, 2` of the third are assigned `2` and `1` times, giving the estimates
`2 / (2/3 · 4) = 3/4` and `1 / (1/4 · 4) = 1`. A product of copies of the read law satisfies
the hypotheses of the sample-size bound.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.UniqueLmerAbundance

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance

/-- Three reference genomes over the letters `0, 1, 2`. -/
def G3 : Fin 3 → List ℕ := ![[0, 0, 0, 1], [1, 1, 0], [2, 1, 0, 1, 1]]

/-- The sample of the reference genomes `0` and `2`. -/
def s2 : Fin 2 → Fin 3 := ![0, 2]

/-- The abundances `1/3` and `2/3`. -/
noncomputable def p2 : Fin 2 → ℝ := ![1 / 3, 2 / 3]

/-- Four reads: offsets `0` and `1` of the first sample genome, `0` and `2` of the second. -/
def x4 : Fin 4 → Fin 2 × ℕ := ![(0, 0), (0, 1), (1, 0), (1, 2)]

-- `lmer`: the `2`-mer of `[2, 1, 0, 1, 1]` at offset `2` is `[0, 1]`; near the end it is shorter.
example : lmer 2 [2, 1, 0, 1, 1] 2 = [0, 1] := rfl
example : lmer 2 [0, 0, 0, 1] 3 = [1] := rfl
example : lmer 3 [2, 1, 0, 1, 1] 1 ≠ lmer 3 [2, 1, 0, 1, 1] 2 := by decide

-- `numLmers`: `|g| + 1 - L`, and `0` once `L > |g|`.
example : numLmers 2 [2, 1, 0, 1, 1] = 4 := rfl
example : numLmers 4 [0, 0, 0, 1] = 1 := rfl
example : numLmers 5 [0, 0, 0, 1] = 0 := rfl
example : numLmers 0 [1, 1, 0] = 4 := rfl

-- `IsUniqueTo`: `00` is unique to the first genome; `01` also occurs in the third; `00` is not
-- a substring of the second; `21` is unique to the third.
example : IsUniqueTo G3 [0, 0] 0 := by decide
example : ¬ IsUniqueTo G3 [0, 1] 0 := by decide
example : ¬ IsUniqueTo G3 [0, 0] 1 := by decide
example : IsUniqueTo G3 [2, 1] 2 := by decide
example : ¬ IsUniqueTo G3 [1, 0] 1 := by decide
-- A word occurring in no reference genome is unique to none of them.
example : ¬ IsUniqueTo G3 [2, 2] 0 := by decide
-- A unique word that is not a prefix of its genome: `001` sits at offset `1` of `[0, 0, 0, 1]`.
example : IsUniqueTo G3 [0, 0, 1] 0 := by decide

-- `uniqueLmerCount` counts offsets, so both copies of `00` count.
example : uniqueLmerCount 2 G3 0 = 2 := by decide
example : uniqueLmerCount 2 G3 1 = 0 := by decide
example : uniqueLmerCount 2 G3 2 = 1 := by decide
-- Longer `L`-mers: the first genome has the `3`-mers `000, 001` and the single `4`-mer `0001`.
example : uniqueLmerCount 3 G3 0 = 2 := by decide
example : uniqueLmerCount 4 G3 0 = 1 := by decide

private theorem uniqueFraction_G3 :
    uniqueFraction 2 G3 0 = 2 / 3 ∧ uniqueFraction 2 G3 1 = 0 ∧ uniqueFraction 2 G3 2 = 1 / 4 := by
  have h0 : uniqueLmerCount 2 G3 0 = 2 := by decide
  have h1 : uniqueLmerCount 2 G3 1 = 0 := by decide
  have h2 : uniqueLmerCount 2 G3 2 = 1 := by decide
  have n0 : numLmers 2 (G3 0) = 3 := rfl
  have n1 : numLmers 2 (G3 1) = 2 := rfl
  have n2 : numLmers 2 (G3 2) = 4 := rfl
  simp only [uniqueFraction, h0, h1, h2, n0, n1, n2]
  norm_num

-- `uniqueFraction`: `2/3` (not the distinct-word share `1/2`), `0` and `1/4`.
example : uniqueFraction 2 G3 0 = 2 / 3 := uniqueFraction_G3.1
example : uniqueFraction 2 G3 0 ≠ 1 / 2 := by rw [uniqueFraction_G3.1]; norm_num
example : uniqueFraction 2 G3 1 = 0 := uniqueFraction_G3.2.1
example : uniqueFraction 2 G3 2 = 1 / 4 := uniqueFraction_G3.2.2

private theorem lmerMass_s2 : lmerMass 2 G3 s2 p2 = 11 / 3 := by
  have n0 : numLmers 2 (G3 (s2 0)) = 3 := rfl
  have n1 : numLmers 2 (G3 (s2 1)) = 4 := rfl
  simp only [lmerMass, Fin.sum_univ_two, n0, n1, p2]
  norm_num

-- `lmerMass`: `1/3 · 3 + 2/3 · 4 = 11/3`.
example : lmerMass 2 G3 s2 p2 = 11 / 3 := lmerMass_s2

private theorem unnormalizedAbundance_s2 :
    unnormalizedAbundance 2 G3 s2 p2 0 = 3 / 11 ∧ unnormalizedAbundance 2 G3 s2 p2 1 = 8 / 11 := by
  have n0 : numLmers 2 (G3 (s2 0)) = 3 := rfl
  have n1 : numLmers 2 (G3 (s2 1)) = 4 := rfl
  simp only [unnormalizedAbundance, lmerMass_s2]
  simp only [n0, n1, p2]
  norm_num

-- `unnormalizedAbundance`: `3/11` and `8/11`, not the abundances `1/3` and `2/3`.
example : unnormalizedAbundance 2 G3 s2 p2 0 = 3 / 11 := unnormalizedAbundance_s2.1
example : unnormalizedAbundance 2 G3 s2 p2 1 = 8 / 11 := unnormalizedAbundance_s2.2
example : unnormalizedAbundance 2 G3 s2 p2 1 ≠ p2 1 := by
  rw [unnormalizedAbundance_s2.2]
  simp only [p2]
  norm_num

-- `minUniqueFraction` and `minUnnormalizedAbundance`: the smaller of `2/3, 1/4` and of
-- `3/11, 8/11`.
example : minUniqueFraction 2 G3 s2 = 1 / 4 := by
  have h := uniqueFraction_G3
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ => ?_)
  · exact (Finset.inf'_le _ (mem_univ 1)).trans_eq h.2.2
  · fin_cases i
    · change 1 / 4 ≤ uniqueFraction 2 G3 0
      rw [h.1]
      norm_num
    · exact h.2.2.ge

example : minUnnormalizedAbundance 2 G3 s2 p2 = 3 / 11 := by
  have h := unnormalizedAbundance_s2
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ => ?_)
  · exact (Finset.inf'_le _ (mem_univ 0)).trans_eq h.1
  · fin_cases i
    · exact h.1.ge
    · change 3 / 11 ≤ unnormalizedAbundance 2 G3 s2 p2 1
      rw [h.2]
      norm_num

-- `readLaw`: the offset `3` of the second sample genome has mass `2/11`, the same offset of the
-- first (which has only `3` offsets) has mass `0`, and offset `0` of the first has mass `1/11`.
private theorem readLaw_singleton (r : Fin 2 × ℕ) :
    readLaw 2 G3 s2 p2 {r} = ∑ i, ∑ j ∈ range (numLmers 2 (G3 (s2 i))),
      if (i, j) = r then ENNReal.ofReal (p2 i / lmerMass 2 G3 s2 p2) else 0 := by
  simp only [readLaw, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

example : readLaw 2 G3 s2 p2 {(1, 3)} = ENNReal.ofReal (2 / 11) := by
  have n0 : numLmers 2 (G3 (s2 0)) = 3 := rfl
  have n1 : numLmers 2 (G3 (s2 1)) = 4 := rfl
  rw [readLaw_singleton, Fin.sum_univ_two, n0, n1, lmerMass_s2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Prod.mk.injEq]
  simp [p2]
  norm_num

example : readLaw 2 G3 s2 p2 {(0, 3)} = 0 := by
  have n0 : numLmers 2 (G3 (s2 0)) = 3 := rfl
  have n1 : numLmers 2 (G3 (s2 1)) = 4 := rfl
  rw [readLaw_singleton, Fin.sum_univ_two, n0, n1]
  simp

example : readLaw 2 G3 s2 p2 {(0, 0)} = 11⁻¹ := by
  have n0 : numLmers 2 (G3 (s2 0)) = 3 := rfl
  have n1 : numLmers 2 (G3 (s2 1)) = 4 := rfl
  rw [readLaw_singleton, Fin.sum_univ_two, n0, n1, lmerMass_s2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Prod.mk.injEq]
  norm_num [p2]
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

-- `assignedReads`: the two reads of `00` go to the first sample genome, the read of `21` to the
-- second, and the read of `01` (shared by both) to neither.
example : assignedReads 2 G3 s2 x4 0 = 2 := by decide
example : assignedReads 2 G3 s2 x4 1 = 1 := by decide
example : assignedReads 2 G3 s2 ![(1, 2)] 0 + assignedReads 2 G3 s2 ![(1, 2)] 1 = 0 := by decide

-- `abundanceEstimate`: `2 / (2/3 · 4) = 3/4` and `1 / (1/4 · 4) = 1`.
example : abundanceEstimate 2 G3 s2 x4 0 = 3 / 4 := by
  have hc : assignedReads 2 G3 s2 x4 0 = 2 := by decide
  have hq : uniqueFraction 2 G3 (s2 0) = 2 / 3 := uniqueFraction_G3.1
  simp only [abundanceEstimate, hc, hq]
  norm_num

example : abundanceEstimate 2 G3 s2 x4 1 = 1 := by
  have hc : assignedReads 2 G3 s2 x4 1 = 1 := by decide
  have hq : uniqueFraction 2 G3 (s2 1) = 1 / 4 := uniqueFraction_G3.2.2
  simp only [abundanceEstimate, hc, hq]
  norm_num

-- The read law of the sample is a probability measure, and independent reads with this law,
-- the coordinates of a product measure, satisfy the hypotheses of the sample-size bound; part
-- (iii) at `ζ = 1/2`.
private theorem p2_pos : ∀ i, 0 < p2 i := by
  intro i
  fin_cases i <;> simp [p2]

private theorem uniqueFraction_s2_pos : ∀ i, 0 < uniqueFraction 2 G3 (s2 i) := by
  intro i
  fin_cases i
  · change 0 < uniqueFraction 2 G3 0
    rw [uniqueFraction_G3.1]
    norm_num
  · change 0 < uniqueFraction 2 G3 2
    rw [uniqueFraction_G3.2.2]
    norm_num

example (n : ℕ) (hn : 0 < n) :
    have : IsProbabilityMeasure (readLaw 2 G3 s2 p2) :=
      isProbabilityMeasure_readLaw (fun i => (p2_pos i).le) (by rw [lmerMass_s2]; norm_num)
    1 - 1 / 2 ≤ (Measure.pi fun _ : Fin n => readLaw 2 G3 s2 p2).real
      {ω | ∑ i, |abundanceEstimate 2 G3 s2 (fun t => ω t) i - unnormalizedAbundance 2 G3 s2 p2 i|
        ≤ √(2 * (Real.log (1 / (1 / 2)) + (Fintype.card (Fin 2) + 1)) /
          (n * minUniqueFraction 2 G3 s2 ^ 2))} := by
  intro _
  exact (sampleSizeBound (by decide) p2_pos uniqueFraction_s2_pos
    (fun t => (measurePreserving_eval (fun _ => readLaw 2 G3 s2 p2) t).hasLaw)
    (iIndepFun_pi (X := fun _ b => b) fun _ => aemeasurable_id) (by norm_num)
    (by norm_num)).2.2 hn

end DomainsTest.Biology.ComputationalBiology.UniqueLmerAbundance
