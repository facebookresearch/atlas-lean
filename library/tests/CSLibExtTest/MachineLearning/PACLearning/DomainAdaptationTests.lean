/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.DomainAdaptation

/-!
# Domain adaptation bound tests

Tightness and boundary checks on the instance space `Bool` with the two-member
class `{fun _ => false, id}`: factor-two tightness of the main bound at opposite
input points, lambda tightness at equal input marginals, identical domains, the
empty class, and the deterministic-labelling bridge from joint `error` to
`trueError`.
-/

namespace Cslib.MachineLearning.PACLearning.DomainAdaptation

open MeasureTheory
open scoped ENNReal

-- Factor-two tightness: opposite input points give divergence `2`.
example : hDeltaHDivergence ({fun _ => false, id} : ConceptClass Bool Bool)
    ((Measure.dirac ((false, false) : Bool × Bool)).map Prod.fst)
    ((Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst) = 2 := by
  have hSmap : (Measure.dirac ((false, false) : Bool × Bool)).map Prod.fst
      = Measure.dirac false :=
    Measure.map_dirac' measurable_fst _
  have hTmap : (Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst
      = Measure.dirac true :=
    Measure.map_dirac' measurable_fst _
  rw [hSmap, hTmap, hDeltaHDivergence_eq_pairwise]
  have hsup : (⨆ h₁ ∈ ({fun _ => false, id} : ConceptClass Bool Bool),
      ⨆ h₂ ∈ ({fun _ => false, id} : ConceptClass Bool Bool),
      ((trueError (Measure.dirac false) h₂ h₁ -
        trueError (Measure.dirac true) h₂ h₁) ⊔
      (trueError (Measure.dirac true) h₂ h₁ -
        trueError (Measure.dirac false) h₂ h₁))) = 1 := by
    apply le_antisymm
    · refine iSup_le fun h₁ => iSup_le fun _ => iSup_le fun h₂ =>
        iSup_le fun _ => ?_
      refine sup_le ?_ ?_ <;> exact tsub_le_self.trans prob_le_one
    · have hmem0 : (fun _ => false) ∈
          ({fun _ => false, id} : ConceptClass Bool Bool) := by simp
      have hmem1 : id ∈ ({fun _ => false, id} : ConceptClass Bool Bool) := by
        simp
      have hz : trueError (Measure.dirac false) id (fun _ => false) = 0 := by
        simp [trueError]
      have ho : trueError (Measure.dirac true) id (fun _ => false) = 1 := by
        simp [trueError]
      have hgap : ((trueError (Measure.dirac false) id (fun _ => false) -
          trueError (Measure.dirac true) id (fun _ => false)) ⊔
        (trueError (Measure.dirac true) id (fun _ => false) -
          trueError (Measure.dirac false) id (fun _ => false))) = 1 := by
        rw [hz, ho]
        simp
      rw [← hgap]
      exact le_iSup_of_le _ (le_iSup_of_le hmem0
        (le_iSup_of_le _ (le_iSup_of_le hmem1 le_rfl)))
  rw [hsup, mul_one]

-- Factor-two tightness: the joint optimal error vanishes.
example : jointOptimalError (Measure.dirac ((false, false) : Bool × Bool))
    (Measure.dirac ((true, false) : Bool × Bool))
    ({fun _ => false, id} : ConceptClass Bool Bool) = 0 := by
  have eSc0 : error (Measure.dirac ((false, false) : Bool × Bool))
      (fun _ => false) = 0 := by
    simp [error]
  have eTc0 : error (Measure.dirac ((true, false) : Bool × Bool))
      (fun _ => false) = 0 := by
    simp [error]
  unfold jointOptimalError
  apply le_antisymm
  · refine iInf_le_of_le (fun _ => false) (iInf_le_of_le ?_ ?_)
    · simp
    · rw [eSc0, eTc0, add_zero]
  · exact zero_le

-- Factor-two tightness: source error of the identity.
example : error (Measure.dirac ((false, false) : Bool × Bool)) id = 0 := by
  simp [error]

-- Factor-two tightness: target error of the identity.
example : error (Measure.dirac ((true, false) : Bool × Bool)) id = 1 := by
  simp [error]

-- Factor-two tightness: the main bound is an equality for the identity.
example : error (Measure.dirac ((true, false) : Bool × Bool)) id
    = error (Measure.dirac ((false, false) : Bool × Bool)) id +
      (hDeltaHDivergence ({fun _ => false, id} : ConceptClass Bool Bool)
        ((Measure.dirac ((false, false) : Bool × Bool)).map Prod.fst)
        ((Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst) / 2) +
      jointOptimalError (Measure.dirac ((false, false) : Bool × Bool))
        (Measure.dirac ((true, false) : Bool × Bool))
        ({fun _ => false, id} : ConceptClass Bool Bool) := by
  have hmem1 : id ∈ ({fun _ => false, id} : ConceptClass Bool Bool) := by simp
  apply le_antisymm
  · exact target_error_bound _ _ _ hmem1
  · have eSid : error (Measure.dirac ((false, false) : Bool × Bool)) id = 0 := by
      simp [error]
    have eTid : error (Measure.dirac ((true, false) : Bool × Bool)) id = 1 := by
      simp [error]
    have eSc0 : error (Measure.dirac ((false, false) : Bool × Bool))
        (fun _ => false) = 0 := by
      simp [error]
    have eTc0 : error (Measure.dirac ((true, false) : Bool × Bool))
        (fun _ => false) = 0 := by
      simp [error]
    have hSmap : (Measure.dirac ((false, false) : Bool × Bool)).map Prod.fst
        = Measure.dirac false :=
      Measure.map_dirac' measurable_fst _
    have hTmap : (Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst
        = Measure.dirac true :=
      Measure.map_dirac' measurable_fst _
    have hD2 : hDeltaHDivergence ({fun _ => false, id} : ConceptClass Bool Bool)
        ((Measure.dirac ((false, false) : Bool × Bool)).map Prod.fst)
        ((Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst) ≤ 2 := by
      rw [hSmap, hTmap]
      exact hDeltaHDivergence_le_two _ _ _
    have hJ : jointOptimalError (Measure.dirac ((false, false) : Bool × Bool))
        (Measure.dirac ((true, false) : Bool × Bool))
        ({fun _ => false, id} : ConceptClass Bool Bool) ≤ 0 := by
      unfold jointOptimalError
      refine iInf_le_of_le (fun _ => false) (iInf_le_of_le ?_ ?_)
      · simp
      · rw [eSc0, eTc0, add_zero]
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2netop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    have h22 : (2 : ℝ≥0∞) / 2 = 1 := by
      rw [div_eq_mul_inv, ENNReal.mul_inv_cancel h2ne0 h2netop]
    rw [eSid, eTid]
    calc (0 : ℝ≥0∞) + _ / 2 + _ ≤ 0 + 2 / 2 + 0 := by gcongr
      _ = 1 := by rw [h22]; simp

-- Lambda tightness: the two input marginals coincide.
example : (Measure.dirac ((true, true) : Bool × Bool)).map Prod.fst
    = (Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst := by
  have hS : (Measure.dirac ((true, true) : Bool × Bool)).map Prod.fst
      = Measure.dirac true :=
    Measure.map_dirac' measurable_fst _
  have hT : (Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst
      = Measure.dirac true :=
    Measure.map_dirac' measurable_fst _
  rw [hS, hT]

-- Lambda tightness: equal marginals give divergence `0`.
example : hDeltaHDivergence ({fun _ => false, id} : ConceptClass Bool Bool)
    ((Measure.dirac ((true, true) : Bool × Bool)).map Prod.fst)
    ((Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst) = 0 := by
  have hSmap : (Measure.dirac ((true, true) : Bool × Bool)).map Prod.fst
      = Measure.dirac true :=
    Measure.map_dirac' measurable_fst _
  have hTmap : (Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst
      = Measure.dirac true :=
    Measure.map_dirac' measurable_fst _
  rw [hSmap, hTmap]
  exact hDeltaHDivergence_self _ _

-- Lambda tightness: the joint optimal error is `1`.
example : jointOptimalError (Measure.dirac ((true, true) : Bool × Bool))
    (Measure.dirac ((true, false) : Bool × Bool))
    ({fun _ => false, id} : ConceptClass Bool Bool) = 1 := by
  have eSid : error (Measure.dirac ((true, true) : Bool × Bool)) id = 0 := by
    simp [error]
  have eTid : error (Measure.dirac ((true, false) : Bool × Bool)) id = 1 := by
    simp [error]
  have eSc0 : error (Measure.dirac ((true, true) : Bool × Bool))
      (fun _ => false) = 1 := by
    simp [error]
  have eTc0 : error (Measure.dirac ((true, false) : Bool × Bool))
      (fun _ => false) = 0 := by
    simp [error]
  unfold jointOptimalError
  apply le_antisymm
  · refine iInf_le_of_le id (iInf_le_of_le ?_ ?_)
    · simp
    · rw [eSid, eTid, zero_add]
  · refine le_iInf fun h => le_iInf fun hh => ?_
    have hcases : h = (fun _ => false) ∨ h = id := by simpa using hh
    rcases hcases with rfl | rfl
    · rw [eSc0, eTc0, add_zero]
    · rw [eSid, eTid, zero_add]

-- Lambda tightness: the main bound is an equality for the identity.
example : error (Measure.dirac ((true, false) : Bool × Bool)) id
    = error (Measure.dirac ((true, true) : Bool × Bool)) id +
      (hDeltaHDivergence ({fun _ => false, id} : ConceptClass Bool Bool)
        ((Measure.dirac ((true, true) : Bool × Bool)).map Prod.fst)
        ((Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst) / 2) +
      jointOptimalError (Measure.dirac ((true, true) : Bool × Bool))
        (Measure.dirac ((true, false) : Bool × Bool))
        ({fun _ => false, id} : ConceptClass Bool Bool) := by
  have hmem1 : id ∈ ({fun _ => false, id} : ConceptClass Bool Bool) := by simp
  apply le_antisymm
  · exact target_error_bound _ _ _ hmem1
  · have eSid : error (Measure.dirac ((true, true) : Bool × Bool)) id = 0 := by
      simp [error]
    have eTid : error (Measure.dirac ((true, false) : Bool × Bool)) id = 1 := by
      simp [error]
    have eSc0 : error (Measure.dirac ((true, true) : Bool × Bool))
        (fun _ => false) = 1 := by
      simp [error]
    have eTc0 : error (Measure.dirac ((true, false) : Bool × Bool))
        (fun _ => false) = 0 := by
      simp [error]
    have hSmap : (Measure.dirac ((true, true) : Bool × Bool)).map Prod.fst
        = Measure.dirac true :=
      Measure.map_dirac' measurable_fst _
    have hTmap : (Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst
        = Measure.dirac true :=
      Measure.map_dirac' measurable_fst _
    have hdiv0 : hDeltaHDivergence ({fun _ => false, id} : ConceptClass Bool Bool)
        ((Measure.dirac ((true, true) : Bool × Bool)).map Prod.fst)
        ((Measure.dirac ((true, false) : Bool × Bool)).map Prod.fst) = 0 := by
      rw [hSmap, hTmap]
      exact hDeltaHDivergence_self _ _
    have hJ1 : jointOptimalError (Measure.dirac ((true, true) : Bool × Bool))
        (Measure.dirac ((true, false) : Bool × Bool))
        ({fun _ => false, id} : ConceptClass Bool Bool) = 1 := by
      unfold jointOptimalError
      apply le_antisymm
      · refine iInf_le_of_le id (iInf_le_of_le ?_ ?_)
        · simp
        · rw [eSid, eTid, zero_add]
      · refine le_iInf fun h => le_iInf fun hh => ?_
        have hcases : h = (fun _ => false) ∨ h = id := by simpa using hh
        rcases hcases with rfl | rfl
        · rw [eSc0, eTc0, add_zero]
        · rw [eSid, eTid, zero_add]
    have h02 : (0 : ℝ≥0∞) / 2 = 0 := by
      rw [div_eq_mul_inv, zero_mul]
    rw [eSid, eTid, hdiv0, hJ1, h02]
    simp

-- Identical domains: the divergence term vanishes.
example : hDeltaHDivergence ({fun _ => false, id} : ConceptClass Bool Bool)
    ((Measure.dirac ((false, true) : Bool × Bool)).map Prod.fst)
    ((Measure.dirac ((false, true) : Bool × Bool)).map Prod.fst) = 0 :=
  hDeltaHDivergence_self _ _

-- Identical domains: joint optimal error is twice `optimalError`.
example : jointOptimalError (Measure.dirac ((false, true) : Bool × Bool))
    (Measure.dirac ((false, true) : Bool × Bool))
    ({fun _ => false, id} : ConceptClass Bool Bool)
    = 2 * optimalError (Measure.dirac ((false, true) : Bool × Bool))
      ({fun _ => false, id} : ConceptClass Bool Bool) :=
  jointOptimalError_self _ _

-- Empty class: the divergence is `0`.
example (μ₁ μ₂ : Measure Bool) :
    hDeltaHDivergence (∅ : ConceptClass Bool Bool) μ₁ μ₂ = 0 := by
  have hempty : symmDiffClass (∅ : ConceptClass Bool Bool) = ∅ := by
    ext g
    simp [symmDiffClass]
  have hbot : (⊥ : ℝ≥0∞) = 0 := rfl
  unfold hDeltaHDivergence hDivergence
  rw [hempty, iSup_emptyset, hbot, mul_zero]

-- Empty class: the joint optimal error is `⊤`.
example (S T : Measure (Bool × Bool)) :
    jointOptimalError S T (∅ : ConceptClass Bool Bool) = ⊤ := by
  unfold jointOptimalError
  rw [iInf_emptyset]

-- Deterministic labelling: joint `error` under a graph pushforward is `trueError`.
example (μ : Measure Bool) [IsFiniteMeasure μ] (c h : Bool → Bool) :
    error (μ.map fun x => (x, c x)) h = trueError μ c h :=
  (trueError_eq_error_map μ (measurable_of_countable _) h
    MeasurableSet.of_discrete).symm

#print axioms hDeltaHDivergence_eq_pairwise
#print axioms hDivergence_symm
#print axioms hDeltaHDivergence_symm
#print axioms hDivergence_self
#print axioms hDivergence_le_two
#print axioms hDeltaHDivergence_le_two
#print axioms hDeltaHDivergence_self
#print axioms trueError_le_trueError_add_half_hDeltaHDivergence
#print axioms abs_trueError_sub_le_half_hDeltaHDivergence_toReal
#print axioms error_le_trueError_add_error
#print axioms trueError_le_error_add_error
#print axioms target_error_bound
#print axioms jointOptimalError_eq_at_minimizer
#print axioms jointOptimalError_self

end Cslib.MachineLearning.PACLearning.DomainAdaptation
