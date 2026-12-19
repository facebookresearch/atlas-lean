/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.NandTruthTableDensity
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity

/-! Checks of the uniform probability interpretation and the gate-count convention. -/

namespace Cslib.Circuits

local notation "Nand" => (Signature.mk Unit (fun _ => 2))
local notation "evalNand" => ((fun _ x => !(x 0 && x 1)) : Interpretation Nand Bool)

-- Dividing the exact counts really does give the requested small probability, in ℚ.
example (n : ℕ) (hn : 1000 < n) :
    ((computableFunctions evalNand n (2 ^ n / (1000 * n))).ncard : ℚ) /
      Fintype.card ((Fin n → Bool) → Bool) ≤ 1 / 2 ^ 100 := by
  have denom : 0 < (Fintype.card ((Fin n → Bool) → Bool) : ℚ) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_div_iff₀ denom (by positivity)).2
  rw [one_mul, mul_comm]
  exact_mod_cast nand_truth_table_density_le n hn

-- A circuit with no gate can already output whichever input was designated.
example {n : ℕ} (i : Fin n) : (fun x => x i) ∈ computableFunctions evalNand n 0 :=
  ⟨Circuit.wiring Nand (fun _ : Fin 1 => i), fun _ => rfl, le_rfl⟩

-- Reading one input twice costs one NAND, not two gates or two input literals.
example : (fun x => !(x 0)) ∈ computableFunctions evalNand 1 1 := by
  let c : Circuit Nand 1 1 := ⟨.gate .empty ⟨(), fun _ => .input 0⟩, fun _ => .gate 0⟩
  refine ⟨c, ?_, le_rfl⟩
  intro x
  funext j
  change (!(x 0 && x 0)) = !(x 0)
  simp

end Cslib.Circuits
