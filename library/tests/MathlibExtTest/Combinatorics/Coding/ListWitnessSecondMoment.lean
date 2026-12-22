/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Coding.ListWitnessSecondMoment
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Exact enumeration for three labeled binary words of length two -/

namespace MathlibExtTest.Combinatorics.Coding.ListWitnessSecondMoment

open MathlibExt.Combinatorics.Coding.ListWitnessSecondMoment Finset

private abbrev Book := Fin 3 → Fin 2 → Bool

-- Radius zero: 24 injective tables have no collision witness; a triple collision contributes
-- three witnesses with different label pairs. The other 36 tables have exactly one witness.
example : (univ.filter (fun C : Book ↦ witnesses 0 2 C = 0)).card = 24 ∧
    (univ.filter (fun C : Book ↦ witnesses 0 2 C = 1)).card = 36 ∧
    (univ.filter (fun C : Book ↦ witnesses 0 2 C = 3)).card = 4 := by decide +kernel

-- Radius one: the balls of different centers overlap. Enumerating all 64 tables gives
-- E[W]=432/64=27/4 and E[W²]=2952/64=369/8, hence variance 9/16.
example : (∑ C : Book, witnesses 1 2 C) = 432 ∧ (∑ C : Book, (witnesses 1 2 C) ^ 2) = 2952 := by
  decide +kernel

-- Centers 00 and 01 have two common words. The two witnesses sharing the middle label
-- have joint probability (3/4)^2(2/4)=9/32; 18 of the 64 tables meet both constraints.
example : ((event 1 ![false, false] ({0, 1} : Finset (Fin 3))) ∩
    event 1 ![false, true] {1, 2}).card = 18 := by decide +kernel

end MathlibExtTest.Combinatorics.Coding.ListWitnessSecondMoment
