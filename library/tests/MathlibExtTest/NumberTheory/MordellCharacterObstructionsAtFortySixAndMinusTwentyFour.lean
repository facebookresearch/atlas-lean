/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MordellCharacterObstructionsAtFortySixAndMinusTwentyFour

open MetaMathlibExt

example (x : ℤ) (hx : -4 < x) (h : (x : ZMod 8) = 3) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ)∣x+4 ∧ (p%8=5 ∨ p%8=7) ∧
      ¬IsSquare (-18:ZMod p) ∧ ¬IsSquare ((x^3+46:ℤ):ZMod p) :=
  the_two_quadratic_character_obstructions_at_mordell_constants_forty_six_and_minus_twenty_four.1
    x hx h _ (by simp)
