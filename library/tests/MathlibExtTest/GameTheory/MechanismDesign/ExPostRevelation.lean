/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.MechanismDesign.ExPostRevelation
import Mathlib.Tactic.NormNum

/-!
# Tests for ex-post Nash implementation and the revelation principle

A two-agent coordination game with one type per agent and actions `true` and `false`, each agent
getting `1` when the actions agree and `0` otherwise:

* "both play `true`" is an ex-post Nash equilibrium but not a dominant-strategy profile;
* restricted to the actions it uses, it is a dominant-strategy profile;
* with no payments, the direct mechanism that plays it is dominant-strategy incentive compatible,
  implements the social choice function "both choose `true`", and keeps the equilibrium as a
  Bayesian Nash equilibrium for the prior that puts weight `1` on the only type profile.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.ExPostRevelation

open MathlibExt.GameTheory.MechanismDesign

private noncomputable def coord : ∀ _ : Fin 2, Unit → (Fin 2 → Bool) → ℝ :=
  fun _ _ x => if x 0 = x 1 then 1 else 0

private def allTrue : ∀ _ : Fin 2, Unit → Bool := fun _ _ => true

private theorem coord_le_one (i : Fin 2) (θ : Unit) (x : Fin 2 → Bool) : coord i θ x ≤ 1 := by
  unfold coord
  split <;> norm_num

private theorem coord_allTrue (i : Fin 2) (θ : Unit) : coord i θ (fun _ => true) = 1 := by
  simp [coord]

private theorem allTrue_isExPostNash :
    IsExPostNash (Θ := fun _ : Fin 2 => Unit) (X := fun _ : Fin 2 => Bool) coord id allTrue := by
  rw [isExPostNash_iff]
  intro θ i a
  exact (coord_le_one _ _ _).trans (coord_allTrue i (θ i)).ge

example :
    ¬IsDominantStrategyProfile (Θ := fun _ : Fin 2 => Unit) (X := fun _ : Fin 2 => Bool) coord
      id allTrue := by
  intro h
  have := h 0 () (fun _ => false) false
  norm_num [coord, allTrue, Function.update] at this

example :
    IsDominantStrategyProfile (Θ := fun _ : Fin 2 => Unit) (X := fun i => Set.range (allTrue i))
      coord (fun y : ∀ i, Set.range (allTrue i) => id fun i => (y i).1)
      (fun i θi => ⟨allTrue i θi, θi, rfl⟩) :=
  allTrue_isExPostNash.isDominantStrategyProfile_restrict

-- The coordination game as an indirect mechanism with no payments.
private def noPay : (Fin 2 → Bool) → Fin 2 → ℝ := fun _ _ => 0

private noncomputable def coordPay : ∀ _ : Fin 2, Unit → (Fin 2 → Bool) × (Fin 2 → ℝ) → ℝ :=
  fun i _ o => coord i () o.1 - o.2 i

private theorem coordPay_isExPostNash :
    IsExPostNash (Θ := fun _ : Fin 2 => Unit) (X := fun _ : Fin 2 => Bool) coordPay
      (fun x => (id x, noPay x)) allTrue := by
  rw [isExPostNash_iff]
  intro θ i a
  simp only [coordPay, noPay, sub_zero]
  exact (coord_le_one _ _ _).trans (coord_allTrue i (θ i)).ge

example :
    IsDominantStrategyIncentiveCompatible (Θ := fun _ : Fin 2 => Unit) coordPay
      (fun t => (id (fun j => allTrue j (t j)), noPay (fun j => allTrue j (t j)))) :=
  (revelationPrinciple_exPostNash coordPay_isExPostNash (f := fun _ _ => true)
    (fun _ => rfl)).2.1

example :
    IsBayesNash (Θ := fun _ : Fin 2 => Unit) (fun _ => (1 : ℝ)) (fun _ => by norm_num)
      (by simp) (fun i θ => coordPay i (θ i))
      (fun x => (id x, noPay x)) allTrue :=
  (revelationPrinciple_exPostNash coordPay_isExPostNash (f := fun _ _ => true)
    (fun _ => rfl)).2.2.2.2.2 _ (fun _ => by norm_num) (by simp)

end MathlibExtTest.GameTheory.MechanismDesign.ExPostRevelation
