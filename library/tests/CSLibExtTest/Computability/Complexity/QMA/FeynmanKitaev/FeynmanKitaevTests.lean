/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.Completeness

/-!
# Tests: the Feynman–Kitaev clock Hamiltonian and completeness
-/

@[expose] public section

namespace Cslib.Complexity.Classes.Tests

set_option autoImplicit false

open scoped Matrix
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.FeynmanKitaev

/-! Clock windows: three qubits in the middle, two at either end, one for a single gate. -/

example : clockWindow 5 3 = [1, 2, 3] := by decide
example : clockWindow 5 1 = [0, 1] := by decide
example : clockWindow 5 5 = [3, 4] := by decide
example : clockWindow 1 1 = [0] := by decide

/-! The unary clock index at time `3` has its three low bits set. -/

example : qBit 2 (2 ^ 3 - 1) = 1 := by rw [qBit_two_pow_sub_one]; decide
example : qBit 3 (2 ^ 3 - 1) = 0 := by rw [qBit_two_pow_sub_one]; decide

/-! The index `0b0110` of four clock qubits has the forbidden pattern at positions `0, 1`. -/

example : ¬ ∃ t ≤ 4, (⟨6, by norm_num⟩ : Fin (2 ^ 4)).val = 2 ^ t - 1 := by
  rw [← forall_not_forbidden_iff_exists_unary]
  intro h
  exact h 0 (by norm_num) ⟨by decide, by decide⟩

/-! Completeness, specialized: zero energy for a verifier that accepts with certainty. -/

example {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length)
    {ψ : Fin (2 ^ m) → ℂ} (hψ : sqNorm ψ = 1)
    (hacc : acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) = 1) :
    star (historyState x m a gs ψ) ⬝ᵥ (fkHamiltonian x m a gs *ᵥ historyState x m a gs ψ) =
      0 := by
  rw [historyState_fkHamiltonian_energy hgs hT hψ, hacc]
  simp

#print axioms forall_not_forbidden_iff_exists_unary
#print axioms embedLocal_mul
#print axioms embedLocal_prodAddr_mulVec_tensorProd
#print axioms fkHamiltonian_posSemidef
#print axioms clockHamiltonian_mulVec_eq_zero_iff
#print axioms propHamiltonian_mulVec_legal
#print axioms historyState_energies
#print axioms historyState_fkHamiltonian_energy

end Cslib.Complexity.Classes.Tests
