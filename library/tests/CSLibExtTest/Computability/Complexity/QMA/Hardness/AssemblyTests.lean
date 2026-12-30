/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Hardness.Assembly

/-!
# Tests: zero-term padding and the hardness map
-/

@[expose] public section

namespace Cslib.Complexity.Classes.Tests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.Hardness

/-! The zero term has $16$ entries and is valid on two qubits. -/

example : zeroTerm.2.2.length = 16 := rfl

example : localTermValid 2 zeroTerm := localTermValid_zeroTerm le_rfl

/-! Zero terms do not change the Hamiltonian, even of the empty list. -/

example (n : ℕ) : hamiltonian n (List.replicate 3 zeroTerm) = hamiltonian n [] :=
  hamiltonian_append_replicate_zeroTerm n [] 3

/-! For a gap of $1/10$, ten zero terms suffice. -/

example : padCount (1 / 10) = 10 := by norm_num [padCount]

example : 1 / ((0 : ℚ) + (padCount (1 / 10) : ℚ) + 1) ≤ 1 / 10 :=
  by simpa using one_div_le_of_padCount (g := 1 / 10) (by norm_num) 0

/-! Two zero ancillas keep the acceptance probability of the empty circuit. -/

example (x : List Bool) (m a : ℕ) (ψ : Fin (2 ^ m) → ℂ) :
    acceptProb (applyCircuit (x.length + m + a + 2) [] (initState x m (a + 2) ψ)) =
      acceptProb (applyCircuit (x.length + m + a) [] (initState x m a ψ)) :=
  acceptProb_add_two_ancillas (by simp) ψ

end Cslib.Complexity.Classes.Tests
