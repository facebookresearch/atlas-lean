/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PolarSiblingHistories
import MathlibExt.InformationTheory.InformationMeasures

open InformationTheory InformationTheory.PolarSibling Real

private noncomputable abbrev fair := PMF.uniformFintype Bool
private def source (b : Bool) : (Fin 2 → Bool) × (Fin 2 → Bool) :=
  (fun i ↦ if i = 0 then true else false, fun i ↦ if i = 0 then true else b)
private abbrev H := (Fin 1 → Bool) × (Fin 1 → Bool)
private def past : H := (fun _ ↦ true, fun _ ↦ true)

private theorem past_eq (b : Bool) : oldHistories (1 : Fin 2) (source b) = past := by
  apply Prod.ext <;> funext a <;> rw [show a = (0 : Fin 1) from Fin.eq_zero a] <;> rfl

private theorem fair_entropy : shannonEntropy fair = 1 := by
  rw [shannonEntropy_eq_binEntropy_div_log_two]
  simp [fair, PMF.uniformFintype_apply, ENNReal.toReal_inv, binEntropy_two_inv,
    (log_pos one_lt_two).ne']

private theorem constant_obs {A : Type*} [Fintype A] (a : A) :
    finiteConditionalEntropy (fair.map fun b ↦ (a, b)) = 1 := by
  have h := shannonEntropy_eq_add_finiteConditionalEntropy (fair.map fun b ↦ (a, b))
  rw [shannonEntropy_map_of_injective _ _ (fun _ _ he ↦ congrArg Prod.snd he),
    PMF.map_comp, fair_entropy] at h
  change 1 = shannonEntropy (fair.map (Function.const Bool a)) + _ at h
  rw [shannonEntropy_map_const, zero_add] at h
  exact h.symm

-- Four flat slots, with a completed row (true, true) and a current row (false, fair).
-- Previously transformed slots are (false, true); the third slot reveals the fair bit.
-- Using just the old histories, or augmenting them with the old first bit, leaves one bit
-- of uncertainty instead of zero at the fourth slot.
example : let P := fair.map source
    let Z := P.map (completedEquiv 2)
    finiteConditionalEntropy (Z.map fun z ↦ ((fun j : Fin 3 ↦ z j.castSucc), z 3)) = 0 ∧
      finiteConditionalEntropy (P.map fun w ↦ (oldHistories 1 w, w.2 1)) = 1 ∧
      finiteConditionalEntropy (P.map fun w ↦ ((oldHistories 1 w, w.1 1), w.2 1)) = 1 := by
  intro P Z
  have hs := (sibling_conditional_entropies P 1).2
  change finiteConditionalEntropy (Z.map fun z ↦ ((fun j : Fin 3 ↦ z j.castSucc), z 3)) = _ at hs
  rw [hs]
  simp only [P, PMF.map_comp, Function.comp_def, past_eq]
  simp only [source, show (1 : Fin 2) ≠ 0 by decide, ite_false, Bool.false_xor]
  change finiteConditionalEntropy (fair.map fun b ↦ ((past, b), b)) = 0 ∧ _
  refine ⟨?_, constant_obs past, constant_obs (past, false)⟩
  have h := shannonEntropy_eq_add_finiteConditionalEntropy (fair.map fun b ↦ ((past, b), b))
  rw [shannonEntropy_map_of_injective _ _ (fun _ _ he ↦ congrArg Prod.snd he), PMF.map_comp,
    shannonEntropy_map_of_injective _ _ (fun _ _ he ↦ congrArg Prod.snd he)] at h
  linarith

-- Both inverse maps recover nonempty original histories; the odd prefix keeps the last XOR.
example : (completedEquiv 2).symm ![false, true, true, false] =
    (![true, true], ![true, false]) := by decide

example : (extendedEquiv 2).symm ![false, true, true, false, true] =
    ((![true, true], ![true, false]), true) := by decide
