/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.MealyLanguages

/-! # Tests for the output and fixed-word languages of a Mealy machine -/

namespace Cslib.Automata.MealyMachine.Tests

-- Copy odd-position letters and negate even-position letters, counting from one.
private def alternating : MealyMachine Bool Bool Bool where
  start := true
  step q a := (!q, if q then a else !a)

example : alternating.transduce [false] = [false] := rfl
example : alternating.transduce [false, true] ≠ [false, true] := by decide
example : alternating.transduce (alternating.transduce [false, true]) = [false, true] := rfl

example : Language.IsRegular {w | alternating.transduce w = w} := alternating.isRegular_fixedWords

example : Language.IsRegular {w | alternating.transduce (alternating.transduce w) = w} :=
  alternating.isRegular_fixedWords_secondIterate

-- With no input letters, the only output word is the empty word.
private def noLetters : MealyMachine Unit Empty Bool where
  start := ()
  step _ a := a.elim

example : [] ∈ Set.range noLetters.transduce := ⟨[], rfl⟩
example : [true] ∉ Set.range noLetters.transduce := by
  rintro ⟨_ | ⟨a, _⟩, h⟩
  · cases h
  · exact a.elim

example : Language.IsRegular (Set.range noLetters.transduce) := noLetters.isRegular_range_transduce

#print axioms isRegular_range_transduce
#print axioms isRegular_fixedWords
#print axioms isRegular_fixedWords_secondIterate

end Cslib.Automata.MealyMachine.Tests
