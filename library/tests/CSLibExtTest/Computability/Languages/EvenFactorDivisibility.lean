/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.EvenFactorDivisibility

/-! # Tests for binary divisibility automata -/

open Cslib.Language

private abbrev binaryMultiples (m : ℕ) : Language (Fin 2) :=
  {w | m ∣ Nat.ofDigits 2 (w.reverse.map Fin.val)}

-- Empty input, leading zeroes, and bit order: 001100 is twelve, 00110 is six.
example (m : ℕ) : [] ∈ binaryMultiples m := dvd_zero m
example : [0, 0, 1, 1, 0, 0] ∈ binaryMultiples 12 := by change 12 ∣ 12; decide
example : [0, 0, 1, 1, 0] ∉ binaryMultiples 12 := by change ¬ 12 ∣ 6; decide

-- Three different regimes: a pure power of two, a mixed modulus, and the odd case.
example : IsLeast {n : ℕ | ∃ M : DFA (Fin 2) (Fin n), M.accepts = binaryMultiples 8} 4 :=
  EvenFactorDivisibility.isLeast_stateCount (d := 1) (by decide) 3

example : IsLeast {n : ℕ | ∃ M : DFA (Fin 2) (Fin n), M.accepts = binaryMultiples 12} 5 :=
  EvenFactorDivisibility.isLeast_stateCount (d := 3) (by decide) 2

example : IsLeast {n : ℕ | ∃ M : DFA (Fin 2) (Fin n), M.accepts = binaryMultiples 7} 7 :=
  EvenFactorDivisibility.isLeast_stateCount (d := 7) (by decide) 0

-- Modulo twelve, values one and four merge despite their different numbers of trailing zeroes.
example : nerodeRel (binaryMultiples 12) [1] [1, 0, 0] := by
  apply (EvenFactorDivisibility.nerode_iff (d := 3) (by decide) 2 _ _).2
  refine ⟨by decide, ?_⟩
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    change (_ ∣ 1) ↔ (_ ∣ 4) <;> decide

-- Three and six have zero odd residue but are separated by one extra zero bit.
example : ¬ nerodeRel (binaryMultiples 12) [1, 1] [1, 1, 0] := by
  intro h
  have hh := nerodeRel_iff.mp h [0]
  change (12 ∣ 6) ↔ (12 ∣ 12) at hh
  exact (by decide : ¬ 12 ∣ 6) (hh.2 (dvd_refl 12))

#print axioms Cslib.Language.EvenFactorDivisibility.nerode_iff
#print axioms Cslib.Language.EvenFactorDivisibility.isLeast_stateCount
