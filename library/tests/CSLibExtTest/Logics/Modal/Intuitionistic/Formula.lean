/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.Intuitionistic.Formula
import Mathlib.Data.Fintype.EquivFin

/-!
# Tests for the syntax of intuitionistic modal logic
-/

namespace Cslib.Modal.Intuitionistic

open Formula

variable {P : Type*} [Countable P] [Infinite P] (φ ψ : Formula P)

example : φ.neg = .imp φ .bot := rfl
example : (top : Formula P) = .neg .bot := rfl

-- The classical expansions are syntactically distinct, even for arbitrary inputs.
example : dia φ ≠ neg (box (neg φ)) := by intro h; cases h
example : and φ ψ ≠ neg (imp φ (neg ψ)) := by intro h; cases h
example : or φ ψ ≠ imp (neg φ) ψ := by intro h; cases h

example : (box (atom 0) : Formula ℕ) ≠ box (atom 1) := by decide

example : (box (and (atom 0) (or (atom 1) (imp top bot))) : Formula ℕ).IsDiamondFree :=
  ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial⟩

example : ¬(box (imp (or φ (and (dia ψ) φ)) top)).IsDiamondFree :=
  fun h ↦ h.1.2.1

example : (neg (box (neg φ))).IsDiamondFree ↔ φ.IsDiamondFree :=
  ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, trivial⟩, trivial⟩⟩

end Cslib.Modal.Intuitionistic
