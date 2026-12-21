/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PolarResidueBlocks

open InformationTheory InformationTheory.PolarResidue Finset

private noncomputable abbrev fair := PMF.uniformFintype Bool
private def input (b : Bool) (k : Fin 2) := if k = 0 then false else b
private def dup (b : Bool) (_ : Fin 2) := b
private noncomputable abbrev col := fair.map input

-- Independent inputs (zero, fair) in each column, and independent columns.
private theorem input_independent : col.map (fun w ↦ (w 0, w 1)) =
    prodJoint (PMF.pure false) fair := by
  rw [PMF.map_comp, prodJoint, PMF.pure_bind]
  rfl

private theorem one_step (b : Bool) : butterfly 1 (input b) = dup b := by
  funext k
  fin_cases k <;> cases b <;> rfl

private theorem duplicate_law : col.map (butterfly 1) = fair.map dup := by
  rw [PMF.map_comp]; exact congrArg (fun f ↦ fair.map f) (funext one_step)

-- At n=4 and j=1 the even and odd columns are independent, but their own two entries are
-- copies of one fair bit. Testing the mixed atom distinguishes that law from the independent
-- product of two fair bits.
example : (productLaw (fun _ : Fin 2 ↦ col)).map (layer 1) =
    productLaw (fun _ : Fin 2 ↦ fair.map dup) ∧
    (col.map (butterfly 1)).map (fun w ↦ (w 0, w 1)) ≠ prodJoint fair fair := by
  constructor
  · rw [layer_product]; simp only [duplicate_law]
  · rw [duplicate_law, PMF.map_comp]
    intro h
    have hm := congrArg (fun q : PMF (Bool × Bool) ↦ q (false, true)) h
    simp [PMF.map_apply, tsum_fintype, dup, prodJoint_apply, fair, PMF.uniformFintype_apply,
      Function.comp_def] at hm

-- Position 2 (row 1, column 0) is determined by position 0; seeing position 1 adds nothing.
example : let W := (productLaw (fun _ : Fin 2 ↦ col)).map (layer 1)
    historyEntropy W 1 0 univ = 0 := by
  intro W
  rw [show historyEntropy W 1 0 univ = _ from historyEntropy_local 1 (fun _ ↦ col) 1 0 univ,
    duplicate_law, PMF.map_comp]
  let f (b : Bool) : (Earlier (1 : Fin 2) (0 : Fin 2) 0 → Bool) × Bool := (fun _ ↦ b, b)
  change finiteConditionalEntropy (fair.map f) = 0
  have h := shannonEntropy_eq_add_finiteConditionalEntropy (fair.map f)
  rw [shannonEntropy_map_of_injective _ _ (fun _ _ he ↦ congrArg Prod.snd he), PMF.map_comp,
    shannonEntropy_map_of_injective] at h
  · linarith
  · intro x y hxy
    exact congrFun hxy (⟨0, Or.inl (by decide)⟩ : Earlier (1 : Fin 2) (0 : Fin 2) 0)
