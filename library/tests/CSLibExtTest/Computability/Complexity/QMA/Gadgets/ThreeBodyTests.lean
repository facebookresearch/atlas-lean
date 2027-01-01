/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Gadgets.ThreeBody
public import CSLibExt.Computability.Complexity.QMA.ProjectionLemma

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.ThreeBodyGadgetTests

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open Matrix
open Cslib.Complexity.Classes.QMA Cslib.Complexity.Classes.QMA.ThreeBodyGadget

/-- The all-zero configuration of two gadgets is a code configuration. -/
theorem isCode_zero : IsCode (fun _ => false : Cfg 2) := by decide

/-- Flipping one mediator qubit leaves the code space. -/
theorem not_isCode_flipBit_zero : ¬ IsCode (flipBit (0, 1) (fun _ => false : Cfg 1)) := by
  decide

/-- Flipping a whole gadget maps $|000\rangle$ to $|111\rangle$. -/
theorem flipGadget_zero : flipGadget 0 (fun _ => false : Cfg 1) = fun _ => true := by decide

/-- One flipped mediator qubit excites exactly one gadget. -/
theorem excitation_flipBit_zero : excitation (flipBit (1, 2) (fun _ => false : Cfg 2)) = 1 := by
  decide

/-- The symmetrized product of three identities is $6 I$, which is positive semidefinite, so the
positivity hypothesis of the gadget theorem is satisfiable. -/
theorem symProd_one_posSemidef :
    (symProd (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))).PosSemidef := by
  have h : symProd (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [symProd, mul_one]
    module
  rw [h]
  exact PosSemidef.one.smul (by norm_num)

/-- Both ground energies in the gadget theorem exist, so its conclusion applies to every
admissible instance: the gadget ground energy is within $\varepsilon$ of the target's. -/
theorem threeBody_gadget_exists {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : ℕ}
    {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) {B : Fin M → Fin 3 → Matrix ι ι ℂ}
    (hB : ∀ j i, (B j i).IsHermitian) (hC : ∀ j, (symProd (B j)).PosSemidef) {γ β : ℝ}
    (hYγ : ‖Y‖ ≤ γ) (hβ : 0 ≤ β) (hBβ : ∀ j i, ‖B j i‖ ≤ β) {ε t : ℝ} (hε : 0 < ε)
    (ht : gadgetThreshold M γ β ε ≤ t) :
    ∃ lamT lamG : ℝ, IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧
        (star x ⬝ᵥ (targetHam Y B *ᵥ x)).re = r} lamT ∧
      IsLeast {r | ∃ x : ι × Cfg M → ℂ, (star x ⬝ᵥ x).re = 1 ∧
        (star x ⬝ᵥ (gadgetHam t Y B *ᵥ x)).re = r} lamG ∧ |lamG - lamT| ≤ ε := by
  obtain ⟨lamT, hT⟩ := exists_isLeast_unit_quadForm (targetHam Y B)
  obtain ⟨lamG, hG⟩ := exists_isLeast_unit_quadForm (gadgetHam t Y B)
  exact ⟨lamT, lamG, hT, hG, threeBody_gadget hY hB hC hYγ hβ hBβ hε ht hT hG⟩

end Cslib.Complexity.Classes.QMA.ThreeBodyGadgetTests
