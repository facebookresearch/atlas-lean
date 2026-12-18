/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AverageCausalEffects
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for average causal effects under interference

A two-unit population with outcomes that depend only on the unit's own treatment
checks the no-interference case: the indirect effect vanishes and the direct effect
is the usual average treatment effect, here `10`. A two-unit population with spillovers
checks the Bernoulli case: the overall effect equals the infinitesimal policy effect at
an interior assignment, with interference genuinely present.

Source: Y. Hu, S. Li and S. Wager, "Average direct and indirect causal effects under
interference", Biometrika (2022), Assumption 1, Definitions 1–4, Theorem 1 and its appendix proof,
https://doi.org/10.1093/biomet/asac008.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.AverageCausalEffects

open WantedExt.Biology.AverageCausalEffectsWanted

private def YnoInterf : Fin 2 → (Fin 2 → Bool) → ℝ :=
  fun i w => (if w i then (10 : ℝ) else 0) + i.val

private theorem YnoInterf_noInterf : ∀ (i : Fin 2) (w w' : Fin 2 → Bool),
    w i = w' i → YnoInterf i w = YnoInterf i w' := by
  intro i w w' h
  simp [YnoInterf, h]

private noncomputable def uniformMass : (Fin 2 → Bool) → ℝ := fun _ => 1 / 4

private theorem uniformMass_nonneg : ∀ w, 0 ≤ uniformMass w := by
  intro w
  simp [uniformMass]

private theorem uniformMass_sum : (∑ w, uniformMass w) = 1 := by
  simp [uniformMass, Finset.sum_const, Finset.card_univ, Fintype.card_pi]

example : averageIndirectEffect YnoInterf uniformMass = 0 := by
  have h := (averageOverallEffect_eq_infinitesimalPolicyEffect 2 (by norm_num) YnoInterf).2
    YnoInterf_noInterf uniformMass uniformMass_nonneg uniformMass_sum
  exact h.1

example : averageDirectEffect YnoInterf uniformMass = 10 := by
  have h := (averageOverallEffect_eq_infinitesimalPolicyEffect 2 (by norm_num) YnoInterf).2
    YnoInterf_noInterf uniformMass uniformMass_nonneg uniformMass_sum
  rw [h.2, Fin.sum_univ_two]
  simp [YnoInterf]

private def Yinterf : Fin 2 → (Fin 2 → Bool) → ℝ :=
  fun i w => (if w 0 then (if w 1 then (3 : ℝ) else 1) else (if w 1 then 2 else 0)) + i.val

private noncomputable def πtest : Fin 2 → ℝ := fun _ => 1 / 2

private theorem πtest_mem : ∀ i, 0 < πtest i ∧ πtest i < 1 := by
  intro i
  norm_num [πtest]

example : averageOverallEffect Yinterf (bernoulliWeight πtest)
    = infinitesimalPolicyEffect Yinterf πtest :=
  (averageOverallEffect_eq_infinitesimalPolicyEffect 2 (by norm_num) Yinterf).1 πtest πtest_mem

example : ∃ (i : Fin 2) (w w' : Fin 2 → Bool), w i = w' i ∧ Yinterf i w ≠ Yinterf i w' := by
  refine ⟨0, ![true, false], ![true, true], rfl, ?_⟩
  simp [Yinterf]

end DomainsTest.Biology.Epidemiology.AverageCausalEffects
