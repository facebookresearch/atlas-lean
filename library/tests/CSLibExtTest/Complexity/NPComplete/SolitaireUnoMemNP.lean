/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SolitaireUnoMemNP

/-! # SOLITAIRE UNO membership tests -/

namespace CSLibExtTest.Complexity.NPComplete.SolitaireUnoMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.SolitaireUno

example : solitaireUnoDec ∈ Cslib.Complexity.NP := solitaireUno_mem_NP

/-- Three cards that can be played as `(1, 1)`, `(1, 2)`, `(2, 2)`. -/
private abbrev three : SolitaireUnoInstance := (2, 2, [(1, 1), (2, 2), (1, 2)])

example : solitaireUnoDec (bitEncode three) = true := by
  refine (solitaireUnoDec_eq_true_iff _).mpr ⟨three, bitDecode_bitEncode three, ?_, ?_⟩
  · rw [wellFormed_iff]
    decide
  · exact (solitaireUnoFeasible_iff _).mpr ⟨[(1, 1), (1, 2), (2, 2)], by decide, by decide⟩

-- The positions `0, 2, 1` give that order; the positions `0, 1, 2` play `(2, 2)` after `(1, 1)`.
example : verify (bitEncode three, bitEncode ([0, 2, 1] : List ℕ)) = true := by decide +kernel

example : verify (bitEncode three, bitEncode ([0, 1, 2] : List ℕ)) = false := by decide +kernel

-- A repeated or a missing position is rejected.
example : verify (bitEncode three, bitEncode ([0, 2, 0] : List ℕ)) = false := by decide +kernel

example : verify (bitEncode three, bitEncode ([0, 2] : List ℕ)) = false := by decide +kernel

-- The position `2` spelled `[false]`, which decodes to `2` but is not canonical, is rejected.
example : verify (bitEncode three,
    bitEncode ([0] : List ℕ) ++ delimit [false] ++ bitEncode ([1] : List ℕ)) = false := by
  decide +kernel

-- No cards at all: the empty order plays them.
example : verify (bitEncode ((0, 0, []) : SolitaireUnoInstance), []) = true := by decide +kernel

-- A card whose color exceeds the number of colors makes the instance malformed.
example : verify (bitEncode ((1, 2, [(2, 1)]) : SolitaireUnoInstance),
    bitEncode ([0] : List ℕ)) = false := by decide +kernel

-- An undecodable instance is rejected.
example : verify ([true], []) = false := by decide +kernel

-- Two cards sharing neither their color nor their number cannot both be played.
example : ¬ SolitaireUnoFeasible (2, 2, [(1, 1), (2, 2)]) := by
  rw [solitaireUnoFeasible_iff]
  rintro ⟨s, hs, hch⟩
  have hsub (t : ℕ × ℕ) (ht : t ∈ s) : t = (1, 1) ∨ t = (2, 2) := by simpa using hs.subset ht
  have hnd : s.Nodup := hs.nodup_iff.mpr (by decide)
  match s, hs.length_eq, hch with
  | [t, t'], _, hch =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have hne : t ≠ t' := by simpa using hnd
    rcases hsub t (by simp) with rfl | rfl <;> rcases hsub t' (by simp) with rfl | rfl <;>
      simp_all

end CSLibExtTest.Complexity.NPComplete.SolitaireUnoMemNP
