/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.RarefiedReference
import MathlibExt.Probability.Distributions.Multinomial
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Exact finite checks of the rarefied reference test -/

namespace Domains.Biology.Omics.RarefiedReference.Tests

open ProbabilityTheory Finset

private def contrast : Contrast (Fin 3) := ⟨{0}, 1, by decide⟩

-- The last category does not contribute to the minimum. The row totals are two and three.
private def counts : Fin 2 → Fin 3 → ℕ := ![![1, 1, 8], ![1, 2, 0]]

example : commonDepth (fun i ↦ contrast.total (counts i)) = 2 := by decide +kernel

-- Sampling two of three positions with two targets can never yield zero hits.
example : hypergeometricReal 3 2 2 1 = 2 / 3 ∧ hypergeometricReal 3 2 2 0 = 0 ∧
    hypergeometricReal 3 2 3 2 = 1 := by norm_num [hypergeometricReal, Nat.choose]

private def groupScore (z : Fin 2 → ℕ) (y : Fin 2 → Bool) : ℚ :=
  ∑ i, if y i then (z i : ℚ) else 0

-- A unique larger score gives p = 1/2; a tie gives p = 1.
example : permutationPValue groupScore ![1, 2] ![false, true] = 1 / 2 ∧
    permutationPValue groupScore ![1, 1] ![false, true] = 1 := by decide +kernel

-- Row one gives one target for certain. Two targets in row two reject only for the first
-- assignment of traits and occur with probability 1/3.
example : contrast.permutationTest counts ![false, true] groupScore (1 / 2) = some (1 / 3) ∧
    contrast.permutationTest counts ![true, false] groupScore (1 / 2) = some 0 := by decide +kernel

example : contrast.permutationTest ![![0, 0, 9], ![1, 2, 0]] ![false, true] groupScore (1 / 2) =
    none := by decide +kernel

private noncomputable def profile : PMF (Fin 3) :=
  PMF.ofFintype (fun a : Fin 3 ↦ ENNReal.ofReal (![1 / 4, 1 / 4, 1 / 2] a)) (by
    norm_num [Fin.sum_univ_succ, ← ENNReal.ofReal_add])

private theorem profile_mass (a : Fin 3) : (profile a).toReal = ![1 / 4, 1 / 4, 1 / 2] a := by
  fin_cases a <;> norm_num [profile, PMF.ofFintype_apply]

example : (contrast.targetShare profile : ℝ) = 1 / 2 := by
  norm_num [Contrast.targetShare, setMass, Contrast.augmented, contrast, profile_mass,
    Finset.sum_insert]

-- At depth one there are just three possible count vectors. The target has mass 1/4,
-- while the target or reference is seen with probability 1/2.
private theorem support_one : piAntidiag (univ : Finset (Fin 3)) 1 =
    {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by decide +kernel

private theorem one_draw (f : (Fin 3 → ℕ) → ℝ) :
    (∑ x ∈ piAntidiag (univ : Finset (Fin 3)) 1,
      multinomialReal 1 (fun a ↦ (profile a).toReal) x * f x) =
    1 / 4 * f ![1, 0, 0] + (1 / 4 * f ![0, 1, 0] + 1 / 2 * f ![0, 0, 1]) := by
  have h₀ : ![1, 0, 0] ∉ ({![0, 1, 0], ![0, 0, 1]} : Finset (Fin 3 → ℕ)) := by decide
  have h₁ : ![0, 1, 0] ∉ ({![0, 0, 1]} : Finset (Fin 3 → ℕ)) := by decide
  rw [support_one, sum_insert h₀, sum_insert h₁, sum_singleton]
  norm_num [multinomialReal, profile_mass, Nat.multinomial, Fin.sum_univ_succ, Fin.prod_univ_succ]

example : (∑ x ∈ piAntidiag (univ : Finset (Fin 3)) 1,
    multinomialReal 1 (fun a ↦ (profile a).toReal) x *
      ((x contrast.target : ℝ) / max 1 (contrast.total x))) = 1 / 4 := by
  rw [one_draw (fun x ↦ (x contrast.target : ℝ) / max 1 (contrast.total x))]
  norm_num [Contrast.total_eq, contrast]

example : (∑ x ∈ piAntidiag (univ : Finset (Fin 3)) 1,
    multinomialReal 1 (fun a ↦ (profile a).toReal) x * (if 0 < contrast.total x then 1 else 0)) =
      1 / 2 := by
  rw [one_draw (fun x ↦ if 0 < contrast.total x then 1 else 0)]
  norm_num [Contrast.total_eq, contrast]

-- Both null conditions are satisfiable even when traits and depths vary.
example {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (y : Ω → T) (n : Ω → ℕ) :
    contrast.IsReference μ (fun _ ↦ profile) y ∧ contrast.JointNull μ (fun _ ↦ profile) y n := by
  refine ⟨⟨Filter.Eventually.of_forall fun _ ↦ ?_, ProbabilityTheory.indepFun_const_left _ _⟩,
    ProbabilityTheory.indepFun_const_left _ _⟩
  norm_num [contrast, setMass, profile_mass]

end Domains.Biology.Omics.RarefiedReference.Tests
