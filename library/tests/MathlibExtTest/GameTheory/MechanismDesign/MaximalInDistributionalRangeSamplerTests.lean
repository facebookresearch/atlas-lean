/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRangeSampler
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.MaximalInDistributionalRangeSampler

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange
open MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.CommonSeed

/-! ### A two-entry menu: a fair coin and a point mass on `true` -/

private noncomputable def menu (k : Bool) : PMF Bool := if k then PMF.pure true else fairLaw

private theorem menu_true : menu true = PMF.pure true := by simp [menu]

private theorem menu_false : menu false = fairLaw := by simp [menu]

-- The seed draws one outcome per entry. Seed (entry false ↦ false, entry true ↦ true) has
-- probability 1/2 · 1.
example : seedLaw menu (fun k ↦ k) = 2⁻¹ := by
  rw [seedLaw_apply, Fintype.prod_bool]
  simp [menu, fairLaw, PMF.pure_apply]

-- The point-mass entry never samples `false`.
example : seedLaw menu (fun _ ↦ false) = 0 := by
  rw [seedLaw_apply, Fintype.prod_bool]
  simp [menu, PMF.pure_apply]

-- The seed law is normalized.
example : ∑ s : Bool → Bool, seedLaw menu s = 1 := by
  simp only [seedLaw_apply]
  exact sum_prod_eq_one menu

example : (seedLaw menu).map (fun s ↦ s false) = fairLaw := by
  rw [seedLaw_map_eval, menu_false]

example : (seedLaw menu).map (fun s ↦ s true) = PMF.pure true := by
  rw [seedLaw_map_eval, menu_true]

/-! ### An explicit MIDR rule on the menu and its sampler -/

private def prefersTrue (v : Fin 2 → Bool → ℝ) : Prop :=
  expectedWelfare v fairLaw ≤ expectedWelfare v (PMF.pure true)

private noncomputable def lawRule (v : Fin 2 → Bool → ℝ) : Set.range menu := by
  classical
  exact if prefersTrue v then ⟨PMF.pure true, true, menu_true⟩ else ⟨fairLaw, false, menu_false⟩

private theorem lawRule_midr : IsMaximalInDistributionalRange (Set.range menu) lawRule := by
  classical
  rintro v ⟨_, k, rfl⟩
  cases k <;> by_cases hp : prefersTrue v <;>
    simp only [lawRule, menu_true, menu_false, hp, ite_true, ite_false] <;>
    first | exact le_rfl | exact hp | exact le_of_lt (lt_of_not_ge hp)

private noncomputable def sampler : RandomizedMechanism (fun _ : Fin 2 ↦ Bool → ℝ)
    (Bool × (Fin 2 → ℝ)) :=
  realizedMechanism menu lawRule (fun _ _ ↦ 0)

-- The constructed mechanism is truthful in expectation; nothing about it is assumed.
example : sampler.IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  realizedMechanism_isTruthfulInExpectation lawRule_midr (fun _ _ _ ↦ rfl)

example : (expectedMechanism menu lawRule (fun _ _ ↦ 0)).IsTruthfulInExpectation
    (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  expectedMechanism_isTruthfulInExpectation lawRule_midr (fun _ _ _ ↦ rfl)

-- Agent 0 values `true` at 1; agent 1 values `false` at 3. Agent 0's lie values `true` at 10.
private def truth (i : Fin 2) (a : Bool) : ℝ :=
  if i = 0 then (if a then 1 else 0) else (if a then 0 else 3)

private def lie : Bool → ℝ := fun a ↦ if a then 10 else 0

private theorem truth_law : (lawRule truth : PMF Bool) = fairLaw := by
  classical
  have hn : ¬ prefersTrue truth := by
    simp only [prefersTrue, expectedWelfare, expectation_fairLaw, expectation_pure]
    norm_num [VCG.welfare, truth, Fin.sum_univ_two]
  simp [lawRule, hn]

private theorem lie_law :
    (lawRule (Function.update truth 0 lie) : PMF Bool) = PMF.pure true := by
  classical
  have hp : prefersTrue (Function.update truth 0 lie) := by
    simp only [prefersTrue, expectedWelfare, expectation_fairLaw, expectation_pure]
    norm_num [VCG.welfare, truth, lie, Fin.sum_univ_two, Function.update]
  simp [lawRule, hp]

-- At the truthful profile, the sampler outputs the fair entry's sample.
example : sampler.map (fun g ↦ (g truth).1) = fairLaw := by
  rw [sampler, realizedMechanism_law, truth_law]

example : sampler.map (fun g ↦ (g (Function.update truth 0 lie)).1) = PMF.pure true := by
  rw [sampler, realizedMechanism_law, lie_law]

private theorem others_zero (r : Fin 2 → Bool → ℝ) (a : Bool) :
    VCG.othersWelfare r 0 a = r 1 a := by
  have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [VCG.othersWelfare, he]

private theorem sampler_pay (r : Fin 2 → Bool → ℝ) :
    ∀ g ∈ sampler.support, (g r).2 0 = (fun a ↦ 0 - VCG.othersWelfare r 0 a) (g r).1 := by
  intro g hg
  rw [sampler, realizedMechanism, PMF.support_map] at hg
  obtain ⟨s, -, rfl⟩ := hg
  rfl

-- Agent 0's expected utility, computed from the sampler: 2 for the truth, 1 for the lie
-- (its true value 1 of `true`, not the reported 10).
example : sampler.HasExpectedUtility (Taxation.quasilinearUtility (fun _ θ ↦ θ)) 0 (truth 0) truth 2 := by
  have h := hasExpectedUtility_of_payments sampler 0 (truth 0) truth
    (fun a ↦ 0 - VCG.othersWelfare truth 0 a) (sampler_pay truth)
  rw [sampler, realizedMechanism_law, truth_law, expectation_fairLaw, expectation_fairLaw,
    others_zero, others_zero] at h
  rw [sampler]
  convert h using 1
  norm_num [truth]

example : sampler.HasExpectedUtility (Taxation.quasilinearUtility (fun _ θ ↦ θ)) 0 (truth 0)
    (Function.update truth 0 lie) 1 := by
  have h := hasExpectedUtility_of_payments sampler 0 (truth 0) (Function.update truth 0 lie)
    (fun a ↦ 0 - VCG.othersWelfare (Function.update truth 0 lie) 0 a) (sampler_pay _)
  rw [sampler, realizedMechanism_law, lie_law, expectation_pure, expectation_pure,
    others_zero] at h
  rw [sampler]
  convert h using 1
  norm_num [truth, Function.update]

/-! ### The argmax sampler for any finite nonempty menu -/

example : (argmaxMechanism menu (fun (_ : Fin 2) _ ↦ (0 : ℝ))).IsTruthfulInExpectation
    (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  argmaxMechanism_isTruthfulInExpectation menu (fun _ _ _ ↦ rfl)

-- A three-entry menu of point masses over three outcomes, with constant pivot terms.
private noncomputable def menu3 (k : Fin 3) : PMF (Fin 3) := PMF.pure k

example : (argmaxMechanism menu3 (fun (_ : Fin 2) _ ↦ (5 : ℝ))).IsTruthfulInExpectation
    (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  argmaxMechanism_isTruthfulInExpectation menu3 (fun _ _ _ ↦ rfl)

-- The argmax rule picks a law of largest expected welfare at the truthful profile.
example : expectedWelfare truth (PMF.pure true) ≤
    expectedWelfare truth (argmaxRule menu truth : PMF Bool) := by
  have h := argmaxRule_isMaximalInDistributionalRange (ι := Fin 2) menu truth
    ⟨PMF.pure true, true, menu_true⟩
  exact h

end MathlibExtTest.GameTheory.MechanismDesign.MaximalInDistributionalRangeSampler
