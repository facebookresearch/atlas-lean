/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReedSolomonAgreementMoments
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Affine messages around a quadratic center

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15 and §5.2, Definition 5.18, pp. 140–141; the examples here check the derived fixed-center counts rather than examples quoted from the source.
-/

open Finset Polynomial InformationTheory.ReedSolomonMoments
private abbrev F := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def sites : Fin 5 ↪ F := Function.Embedding.refl _
private def square (i : Fin 5) : F := (sites i) ^ 2
private noncomputable def hist (a : ℕ) : ℕ :=
  (univ.filter fun m : Fin 2 → F ↦ (agreement sites square m).card = a).card

-- Of the 25 affine messages, ten miss the quadratic everywhere, five are tangent, and
-- ten are secants. Taking the next order yields zero, not another center-independent moment.
example : hist 0 = 10 ∧ hist 1 = 5 ∧ hist 2 = 10 ∧ hist 3 = 0 := by
  simp only [hist, agreement, symbol, Fin.sum_univ_two]; decide
example : (∑ m : Fin 2 → F, (agreement sites square m).card.choose 2) = 10 := by
  simpa [ZMod.card, show (5 : ℕ).choose 2 = 10 by decide] using
    moments sites square 2 (by decide : 2 ≤ 2)
example : (∑ m : Fin 2 → F, (agreement sites square m).card.choose 3) = 0 := by
  simp only [agreement, symbol, Fin.sum_univ_two]; decide

-- The zero word is encoded, unlike the quadratic. At dimension zero the empty coefficient
-- string is still one message: it matches the zero word at every site and the unit at none.
example : (∑ m : Fin 0 → F, (agreement sites (fun _ ↦ 0) m).card.choose 4) = 5 := by
  simp only [agreement, symbol, Finset.univ_eq_empty (α := Fin 0), sum_empty]; decide
example : (univ.filter fun m : Fin 0 → F ↦ (agreement sites (fun _ ↦ 1) m).card = 0).card = 1 := by
  simp only [agreement, symbol, Finset.univ_eq_empty (α := Fin 0), sum_empty]; decide
