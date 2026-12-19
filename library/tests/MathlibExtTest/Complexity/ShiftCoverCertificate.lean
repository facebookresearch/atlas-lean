/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ShiftCoverCertificate
import Mathlib.Data.Fin.VecNotation

open ComplexityTheory.ShiftCover Finset

-- The strict inequality on the sparse side cannot be weakened: these two shifts
-- cover a four-element group with a set of size two, while repeating a shift fails.
example : Covers ({0, 2} : Finset (ZMod 4)) ![0, 1] := by decide
example : ¬ Covers ({0, 2} : Finset (ZMod 4)) ![1, 1] := by decide

-- For a single missing element, failure at two distinct points is disjoint: the
-- four failing ordered pairs are counted exactly by the first-moment bound.
example : (univ.filter fun u : Fin 2 → ZMod 4 ↦ ¬ Covers ({0}ᶜ : Finset (ZMod 4)) u).card = 4 := by
  decide

example (S : Finset (Fin 5 → ZMod 2)) (h : Sᶜ.card ≤ 4) :
    ∃ u : Fin 2 → (Fin 5 → ZMod 2), Covers S u := by
  apply (binary_cover_gap 5 3 (by decide) (by decide) S).2; omega
