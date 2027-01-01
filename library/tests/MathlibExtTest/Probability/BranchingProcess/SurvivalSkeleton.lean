/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.SurvivalSkeleton
import MathlibExt.Probability.BranchingProcess.Binary
import Mathlib.Tactic.NormNum

/-! # Binary supercritical skeleton checks -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability MathlibExt.Probability.GaltonWatson
     MathlibExt.Probability.SurvivalSkeleton
open scoped ENNReal NNReal ProbabilityTheory
namespace MathlibExtTest.SurvivalSkeleton

local notation "mortality" μ:arg =>
  (Subtype.mk (GaltonWatson.extinctionProb μ)
    (And.left (And.left (GaltonWatson.isLeast_extinctionProb μ))) : unitInterval)

private abbrev ν := binaryOffspring (2 / 3)
private instance : IsProbabilityMeasure ν :=
  binaryOffspring_isProbabilityMeasure (by norm_num) (by norm_num)
private lemma qval : extinctionProb ν = 1 / 2 := by
  rw [extinctionProb_binaryOffspring_of_gt (by norm_num) (by norm_num) (by norm_num)]; norm_num
private lemma low : 0 < extinctionProb ν := by rw [qval]; norm_num
private lemma high : extinctionProb ν < 1 := by rw [qval]; norm_num
private abbrev K := conditioned (mortality ν) ν
private abbrev L := MultitypeGaltonWatson.law K
private def pop (m j : ℕ) : Bool → ℕ := fun b ↦ if b then j else m
private lemma one : law ν 1 = ν := by
  change (Measure.dirac 1).bind (Measure.convPow ν) = ν
  rw [Measure.dirac_bind measurable_from_nat, Measure.convPow_one]
private lemma two : ν.real {2} = 2 / 3 := by
  rw [measureReal_def, binaryOffspring_apply_two]; norm_num
private lemma nil_mass : ν.real {0} = 1 / 3 := by
  rw [measureReal_def, binaryOffspring_apply_zero]; norm_num

-- Conditional on extinction, a mortal parent has zero or two mortal children in
-- proportions 2/3 and 1/3. Conditional on survival there need not be a unique spine:
-- the chance of two immortal children is 1/3, and one mortal plus one immortal is 2/3.
example : (L false 1).real {pop 0 0} = 2 / 3 ∧ (L false 1).real {pop 2 0} = 1 / 3 ∧
    (L true 1).real {pop 0 2} = 1 / 3 ∧ (L true 1).real {pop 1 1} = 2 / 3 := by
  simp only [L, K, generation_mass ν low high, one]; norm_num [qval, pop, two, nil_mass, Nat.choose]

-- A genuinely second-generation calculation. Dying by depth two has original mass
-- 11/27; under a mortal root it has mass 22/27, while it is impossible under an
-- immortal root. This distinguishes eventual extinction from extinction by depth two.
private lemma z : (law ν 2).real {0} = 11 / 27 := by
  rw [law_real_zero]
  norm_num [Function.iterate_succ_apply, pgf_binaryOffspring (p := 2 / 3)
    (by norm_num) (by norm_num)]
example : (L false 2).real {0} = 22 / 27 ∧ (L true 2).real {0} = 0 := by
  simp only [L, K, generation_mass ν low high]; norm_num [qval, z]

-- Conditional on the parent surviving to depth 1+h, the chance that both children
-- have descendants at depth h in their own subtrees falls from 1 at h = 0 to 1/2
-- at h = 1 and tends to 1/3, not to 0.
private def both (h : ℕ) := (conditioned (finiteMortality ν h) (law ν 1) true).real {pop 0 2}
example : both 0 = 1 ∧ both 1 = 1 / 2 ∧ Filter.Tendsto both Filter.atTop (nhds (1 / 3)) := by
  have p0 : (finiteMortality ν 0 : ℝ) = 0 := by norm_num [finiteMortality, law, measureReal_def]
  have p1 : (finiteMortality ν 1 : ℝ) = 1 / 3 := by simpa [finiteMortality, one] using nil_mass
  refine ⟨?_, ?_, ?_⟩
  · rw [both, finite_horizon_mass]; norm_num [pop, p0, one, two, nil_mass, Nat.choose]
  · rw [both, finite_horizon_mass]; norm_num [pop, p1, one, two, Nat.choose, z]
  · have h := finite_horizon_limit ν low high true 1 (pop 0 2)
    change Filter.Tendsto
      (fun h ↦ (conditioned (finiteMortality ν h) (law ν 1) true).real {pop 0 2})
       _ _
    rw [generation_mass ν low high] at h; norm_num [pop, one, two, qval, Nat.choose] at h ⊢; exact h

-- With two children surely, extinction has probability zero. Conditioning on a mortal root
-- gives zero measure even at depth zero; starting the two-type count at that root gives unit mass.
private abbrev alwaysTwo := binaryOffspring 1
private instance : IsProbabilityMeasure alwaysTwo :=
  binaryOffspring_isProbabilityMeasure (by norm_num) (by norm_num)
example : (mortality alwaysTwo : ℝ) = 0 ∧
    conditioned (mortality alwaysTwo) (law alwaysTwo 0) false = 0 ∧
    (MultitypeGaltonWatson.law (conditioned (mortality alwaysTwo) alwaysTwo) false 0).real
      {pop 1 0} = 1 := by
  have q : (mortality alwaysTwo : ℝ) = 0 := by
    change extinctionProb alwaysTwo = 0
    rw [extinctionProb_binaryOffspring_of_gt (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨q, ?_, ?_⟩
  swap
  · have start : Pi.single false (1 : ℕ) = pop 1 0 := by funext b; cases b <;> simp [pop]
    simp [MultitypeGaltonWatson.law, start, measureReal_def]
  apply cond_eq_zero_of_meas_eq_zero
  have h := (root_weights alwaysTwo 0).1.trans q
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  simpa using h

end MathlibExtTest.SurvivalSkeleton
