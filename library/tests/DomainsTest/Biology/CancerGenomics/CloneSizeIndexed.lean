/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CloneSizeIndexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for clone-size-indexed progenitor counts and the exact Luria–Delbrück law

Concrete positive and negative examples for the definitions and results of
`Domains.Biology.CancerGenomics.CloneSizeIndexed`.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace DomainsTest.Biology.CancerGenomics.CloneSizeIndexed

open Domains.Biology.CancerGenomics.CloneSizeIndexed

/-- Division probabilities `a = 1/2`, `b = 1/4`, `c = 1/4`. -/
noncomputable def D₁ : DivisionProbs :=
  ⟨1 / 2, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Division probabilities `a = 1/2`, `b = 0`, `c = 1/2`. -/
noncomputable def D₂ : DivisionProbs :=
  ⟨1 / 2, 0, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Division probabilities `a = 0`, `b = 1/2`, `c = 1/2`. -/
noncomputable def D₀ : DivisionProbs :=
  ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Division probabilities `a = 0`, `b = 1`, `c = 0`. -/
noncomputable def Dpd : DivisionProbs :=
  ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### `DivisionProbs` -/

example : D₁.a + D₁.b + D₁.c = 1 := D₁.add_add_eq_one

/-- No division probabilities have `a = 2` and `b = 0`. -/
example : ¬∃ D : DivisionProbs, D.a = 2 ∧ D.b = 0 := by
  rintro ⟨D, ha, hb⟩
  have := D.add_add_eq_one
  have := D.c_nonneg
  linarith

/-! ### `divisionMass`, `divisionStep`, `cloneStep`, `cloneLaw` -/

example : D₁.divisionMass 0 (some 2) = ENNReal.ofReal (1 / 2) := by
  simp [DivisionProbs.divisionMass, D₁]

example : D₁.divisionMass 0 (some 5) = 0 := by
  simp [DivisionProbs.divisionMass]

example : D₁.divisionStep 0 (some 0) = ENNReal.ofReal (1 / 4) := by
  simp [DivisionProbs.divisionStep, PMF.ofFinset_apply, DivisionProbs.divisionMass, D₁]

example : D₁.divisionStep 0 (some 3) = 0 := by
  simp [DivisionProbs.divisionStep, PMF.ofFinset_apply, DivisionProbs.divisionMass]

example : D₁.cloneStep (some 0) = PMF.pure none := rfl

example : D₁.cloneStep (some 1) = D₁.divisionStep 0 := rfl

example : D₁.cloneStep none (some 1) = 0 := by
  simp [DivisionProbs.cloneStep]

example : D₁.cloneLaw 0 = PMF.pure (some 1) := rfl

/-! ### `ballotDiff` -/

example : ballotDiff 3 0 = 1 := by norm_num [ballotDiff]

example : ballotDiff 2 1 = 1 := by norm_num [ballotDiff, Nat.choose]

example : ballotDiff 4 2 = 2 := by norm_num [ballotDiff, Nat.choose]

/-- `binom(3, 2) - binom(3, 1) = 0`, so this ballot difference is not `1`. -/
example : ballotDiff 3 2 ≠ 1 := by norm_num [ballotDiff, Nat.choose]

/-! ### `progenitorProb` and Theorem 2.1, Corollary 2.1 -/

example (k : ℕ) : D₁.progenitorProb 0 k = 0 := rfl

example : D₁.progenitorProb 1 1 = 1 := by
  rw [D₁.progenitorProb_eq_sum le_rfl]
  norm_num [ballotDiff]

/-- A clone of two cells has two progenitors with probability `a`. -/
example : (D₁.cloneLaw 1 (some 2)).toReal = 1 / 2 := by
  change D₁.progenitorProb 2 2 = 1 / 2
  rw [D₁.progenitorProb_eq_sum (by norm_num)]
  norm_num [ballotDiff, D₁]

example : D₁.progenitorProb 3 2 = 1 / 4 := by
  rw [D₁.progenitorProb_eq_sum (by norm_num)]
  norm_num [Finset.sum_range_succ, ballotDiff, D₁]

example : D₁.progenitorProb 1 2 = 0 := by
  rw [D₁.progenitorProb_eq_sum (by norm_num)]
  norm_num

example : D₁.progenitorProb 1 0 = 0 := by
  rw [D₁.progenitorProb_zero_eq_sum]
  norm_num

example : D₁.progenitorProb 2 0 = 1 / 4 := by
  rw [D₁.progenitorProb_zero_eq_sum]
  norm_num [ballotDiff, D₁]

example : D₁.progenitorProb 4 0 = 3 / 64 := by
  rw [D₁.progenitorProb_zero_eq_sum]
  norm_num [Finset.sum_range_succ, ballotDiff, Nat.choose, D₁]

example : D₁.progenitorProb 3 0 ≠ 1 / 4 := by
  rw [D₁.progenitorProb_zero_eq_sum]
  norm_num [Finset.sum_range_succ, ballotDiff, D₁]

/-! ### Generating functions and absorption probabilities -/

/-- For `a = c = 1/2`, `b = 0`, `G(3/5) = 1 - √(16/25) = 1/5`. -/
example : HasSum (fun n => D₂.progenitorProb n 0 * (3 / 5 : ℝ) ^ n) (1 / 5) := by
  have h := D₂.hasSum_absorption_genFun (by norm_num [D₂]) (t := 3 / 5) (by norm_num)
    (by norm_num)
  have hs : √((D₂.b * (3 / 5) - 1) ^ 2 - 4 * D₂.a * D₂.c * (3 / 5) ^ 2) = 4 / 5 := by
    rw [show (D₂.b * (3 / 5) - 1) ^ 2 - 4 * D₂.a * D₂.c * (3 / 5) ^ 2 = (4 / 5) ^ 2 by
      norm_num [D₂]]
    exact Real.sqrt_sq (by norm_num)
  rw [hs] at h
  convert h using 1
  norm_num [D₂]

/-- At `x = 0` the bivariate generating function reduces to `G(t)`. -/
example : HasSum (fun n => ∑ k ∈ range (n + 1), D₂.progenitorProb n k * (0 : ℝ) ^ k *
    (3 / 5 : ℝ) ^ n) (1 / 5) := by
  have h := D₂.hasSum_bivariate_genFun (by norm_num [D₂]) (t := 3 / 5) (x := 0) (by norm_num)
    (by norm_num) (by norm_num [D₂])
  have hs : √((D₂.b * (3 / 5) - 1) ^ 2 - 4 * D₂.a * D₂.c * (3 / 5) ^ 2) = 4 / 5 := by
    rw [show (D₂.b * (3 / 5) - 1) ^ 2 - 4 * D₂.a * D₂.c * (3 / 5) ^ 2 = (4 / 5) ^ 2 by
      norm_num [D₂]]
    exact Real.sqrt_sq (by norm_num)
  rw [hs] at h
  convert h using 1
  norm_num [D₂]

/-- For `a = 1/2`, `c = 1/4`, a clone eventually differentiates with probability `1/2`. -/
example : HasSum (fun n => D₁.progenitorProb n 0) (1 / 2) := by
  have h := D₁.hasSum_absorption_prob (by norm_num [D₁])
  convert h using 1
  norm_num [D₁]

example : ¬HasSum (fun n => D₁.progenitorProb n 0) 1 := by
  intro h
  have h' := D₁.hasSum_absorption_prob (by norm_num [D₁])
  have := h.unique h'
  norm_num [D₁] at this

/-- For `a = c`, a clone differentiates completely with probability `1`. -/
example : HasSum (fun n => D₂.progenitorProb n 0) 1 := by
  have h := D₂.hasSum_absorption_prob (by norm_num [D₂])
  convert h using 1
  norm_num [D₂]

example : D₀.progenitorProb 4 0 = 1 / 8 := by
  rw [D₀.progenitorProb_zero_of_a_eq_zero rfl (by norm_num)]
  norm_num [D₀]

example : HasSum (fun n => D₀.progenitorProb n 0 * (1 / 2 : ℝ) ^ n) (1 / 6) := by
  have h := D₀.hasSum_absorption_genFun_of_a_eq_zero rfl (t := 1 / 2) (by norm_num [D₀])
  convert h using 1
  norm_num [D₀]

example : HasSum (fun n => D₀.progenitorProb n 0) 1 :=
  D₀.hasSum_absorption_prob_of_a_eq_zero rfl (by norm_num [D₀])

example : HasSum (fun n => Dpd.progenitorProb n 0) 0 :=
  Dpd.hasSum_absorption_prob_of_b_eq_one rfl

example : ¬HasSum (fun n => Dpd.progenitorProb n 0) 1 := by
  intro h
  have := h.unique (Dpd.hasSum_absorption_prob_of_b_eq_one rfl)
  norm_num at this

/-! ### The exact Luria–Delbrück law -/

/-- The mutation probability `μ₁ = 1/2`. -/
noncomputable def μh : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

example : mutationOutcome μh true = ENNReal.ofReal (1 / 2) := rfl

example : mutationOutcome μh false = ENNReal.ofReal (1 - 1 / 2) := rfl

example : mutationOutcome μh false ≠ 0 := by
  change ENNReal.ofReal (1 - 1 / 2) ≠ 0
  norm_num

/-- A single mutant cell divides into two mutants with probability `1`. -/
example : mutantStep μh 0 1 2 = 1 := by
  simp [mutantStep, PMF.pure_apply]

example : mutantStep μh 0 1 1 = 0 := by
  simp [mutantStep, PMF.pure_apply]

example : mutantLaw μh 0 = PMF.pure 0 := rfl

example (m : ℕ) : mutantProb μh 0 m = 0 := rfl

example : mutantProb μh 1 0 = 1 := by simp [mutantProb_one]

example : mutantProb μh 1 1 = 0 := by simp [mutantProb_one]

example : mutantProb μh 2 1 = 1 / 2 := by
  rw [mutantProb_eq μh le_rfl le_rfl]
  norm_num [mutantProb_one, μh]

example : mutantProb μh 2 0 = 1 / 2 := by
  rw [mutantProb_zero_eq μh le_rfl]
  norm_num [mutantProb_one, μh]

example : mutantProb μh 2 2 = 0 := by
  rw [mutantProb_eq μh le_rfl (by norm_num)]
  norm_num [mutantProb_one]

example : mutantProb μh 3 2 = 3 / 8 := by
  rw [mutantProb_eq μh (by norm_num) (by norm_num)]
  norm_num
  rw [mutantProb_eq μh le_rfl le_rfl]
  norm_num [mutantProb_one, μh]

example : mutantMean μh 1 = 0 := by
  rw [mutantMean_eq]
  simp

example : mutantMean μh 2 = 1 / 2 := by
  rw [mutantMean_eq]
  norm_num [μh]

example : mutantMean μh 3 = 9 / 8 := by
  rw [mutantMean_eq, show Finset.Icc 1 (3 - 1) = {1, 2} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [show Finset.Icc (3 - 1 + 1) (3 - 1) = ∅ by decide,
    show Finset.Icc (3 - 2 + 1) (3 - 1) = {2} by decide]
  norm_num [μh]

example : mutantMean μh 2 ≠ 0 := by
  rw [mutantMean_eq]
  norm_num [μh]

end DomainsTest.Biology.CancerGenomics.CloneSizeIndexed
