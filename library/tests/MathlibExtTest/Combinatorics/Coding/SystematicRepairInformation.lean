/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.SystematicRepairInformation
import Mathlib.Tactic

open Finset MathlibExt.Combinatorics.Coding.SystematicRepair

namespace SystematicRepairTest

-- Two erased binary symbols; the retained data is one bit. Store their joint parity with the
-- retained bit. Even if that bit is known, this check cannot distinguish all four erased pairs.
private abbrev X := Fin 2 → Bool
private def check (x : X) (y : Bool) (_ : Unit) : Bool := xor (xor (x 0) (x 1)) y
private def B : Finset Unit := univ
private def guess (y : Bool) (t : B → Bool) : X := ![false, xor (t ⟨(), by decide⟩) y]

-- Guessing a zero first coordinate attains the count bound for both retained messages: two
-- successes, not merely one. The two indistinguishable inputs 01 and 10 preclude exact repair.
example : ∀ y, (univ.filter (fun x : X ↦ guess y (fun j : B ↦ check x y j) = x)).card = 2 := by
  decide +kernel

example : ∀ y : Bool, check ![false, true] y () = check ![true, false] y () := by decide

example : ¬∃ recover : Bool → (B → Bool) → X, ∀ x y, recover y (fun j : B ↦ check x y j) = x := by
  rintro ⟨D, hD⟩
  have h := hidden_le_checks (by decide) check B D hD
  have hh : Fintype.card (Fin 2) = 2 := by decide
  have hb : B.card = 1 := by decide
  omega

-- Both check coordinates can suffice: transmit each erased bit XOR the retained bit. No
-- linearity assumption or arithmetic structure on Bool is needed in the counting result.
example : ∀ (x : X) (y : Bool), (fun i ↦ xor (xor (x i) y) y) = x := by decide

end SystematicRepairTest
