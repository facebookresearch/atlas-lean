/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.StructuredSweepFixationFixationTimeAsymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the fixation time of a beneficial allele across colonies

The theorem is applied to two colonies of equal size that exchange migrants at rate `1`, with a
founder in the first colony. The second colony is one migration step away, so the three regimes
give three different limits: `2` for `μ(α) = 3 α`, `5 / 2` for `μ(α) = α ^ (1 / 2)`, and
`1 + S` with a random epidemic time `S` for `μ(α) = 1 / log α`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal ENNReal

namespace DomainsTest.Biology.PopulationGenetics.StructuredSweepFixationFixationTimeAsymptotics

open Domains.Biology.PopulationGenetics.StructuredSweep
open WantedExt.Biology.PopulationGenetics.StructuredSweepFixationWanted

/-- Migration between two colonies at rate `1`. -/
private def b2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1

/-- Two colonies of equal size. -/
private noncomputable def r2 : Fin 2 → ℝ := fun _ => 1 / 2

private theorem model2 : IsMigrationModel b2 r2 where
  nonneg i j h := by simp [b2, h]
  irreducible i j := by
    by_cases h : i = j
    · rw [h]
    · exact Relation.ReflTransGen.single ⟨h, by simp [b2, h]⟩
  rho_pos i := by norm_num [r2]
  sum_rho := by norm_num [r2, Fin.sum_univ_two]
  balance j := by fin_cases j <;> norm_num [r2, b2, Fin.sum_univ_two]

/-- The second colony is reached after one step and not before. -/
private theorem steps2 : percolationSteps (forwardRate b2 r2) 0 = 1 := by
  have h1 : reachSet (forwardRate b2 r2) 0 1 = Set.univ := by
    refine Set.eq_univ_of_forall fun j => ?_
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨0, rfl, by simp, by norm_num [forwardRate, b2, r2]⟩
  refine le_antisymm (Nat.sInf_le h1) (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
  have h2 : reachSet (forwardRate b2 r2) 0 0 = Set.univ := by
    have h3 := Nat.sInf_mem (s := {n | reachSet (forwardRate b2 r2) 0 n = Set.univ}) ⟨1, h1⟩
    rw [← h0]
    exact h3
  have h4 : (1 : Fin 2) ∈ reachSet (forwardRate b2 r2) 0 0 := h2 ▸ Set.mem_univ _
  exact absurd (Set.mem_singleton_iff.1 h4) (by decide)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : ℝ → Measure Ω}
  {ℱ : ℝ → Filtration ℝ≥0 mΩ} {X : ℝ → ℝ≥0 → Ω → Fin 2 → ℝ}

/-- Migration of the order of selection: the limit is `2`. -/
example (hX : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) ∧
    IsFounderSolution α (3 * α) b2 r2 0 (ℱ α) (P α) (X α)) :
    Tendsto (fun α => P α {ω | 1 / 10 ≤ |α / Real.log α * fixationTime (X α) ω - 2|}) atTop
      (𝓝 0) :=
  (fixationTime_asymptotics (μ := fun α => 3 * α) model2
    ((eventually_gt_atTop 0).mono fun α h => by positivity) hX).1
    ((isTheta_refl (fun α : ℝ => α) atTop).const_mul_left (by norm_num)) _ (by norm_num)

/-- Migration of the order of the square root of selection: the limit is `5 / 2`. -/
example (hX : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) ∧
    IsFounderSolution α (α ^ (1 / 2 : ℝ)) b2 r2 0 (ℱ α) (P α) (X α)) :
    Tendsto (fun α => P α {ω | 1 / 10 ≤ |α / Real.log α * fixationTime (X α) ω - 5 / 2|}) atTop
      (𝓝 0) := by
  have h := (fixationTime_asymptotics (μ := fun α => α ^ (1 / 2 : ℝ)) model2
    ((eventually_gt_atTop 0).mono fun α h => Real.rpow_pos_of_pos h _) hX).2.1 (1 / 2)
    ⟨by norm_num, by norm_num⟩ (isTheta_refl _ _) (1 / 10) (by norm_num)
  rw [deterministicEpidemicTime_eq (model2.forwardRate.irreducible 0) (by norm_num), steps2] at h
  norm_num at h ⊢
  exact h

/-- Migration eventually equal to `1 / log α`: convergence in law, with clocks realised as the
coordinates of a product of exponential laws. -/
example (hX : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) ∧
    IsFounderSolution α (1 / Real.log α) b2 r2 0 (ℱ α) (P α) (X α))
    (g : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun α => ∫ ω, g (α / Real.log α * fixationTime (X α) ω) ∂(P α)) atTop
      (𝓝 (∫ e : Fin 2 → ℝ, g (1 + (randomEpidemicTime (forwardRate b2 r2) r2 0
        (fun j => ENNReal.ofReal (e j))).toReal) ∂(Measure.pi fun _ => expMeasure 1))) := by
  have hp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine (fixationTime_asymptotics (μ := fun α => 1 / Real.log α) model2
    ((eventually_gt_atTop 1).mono fun α h => by have := Real.log_pos h; positivity) hX).2.2
    EventuallyEq.rfl (Fin 2 → ℝ) inferInstance (Measure.pi fun _ => expMeasure 1)
    (fun j e => e j) inferInstance ?_ (fun j => ?_) g
  · exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  · exact (measurePreserving_eval (fun _ : Fin 2 => expMeasure 1) j).map_eq

end DomainsTest.Biology.PopulationGenetics.StructuredSweepFixationFixationTimeAsymptotics
