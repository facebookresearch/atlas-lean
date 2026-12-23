/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueDuallyChordalHardness
import CSLibExt.Complexity.NPComplete.CliqueDuallyChordalMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction of SAT to CLIQUE on dually chordal graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.CliqueDuallyChordalHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CliqueClawFree
open MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal
open Cslib.Complexity Cslib.Complexity.Karp

-- The two halves of NP-completeness are about the same language.
example : NPComplete cliqueDuallyChordalDec :=
  ⟨cliqueDuallyChordal_mem_NP, NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_cliqueDuallyChordal⟩

private instance instDecidableRelToGraph (n : ℕ) (bits : List Bool) :
    DecidableRel (toGraph n bits).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ adjBits n bits i j = true))

private instance instDecidableRelGraph (i : CliqueClawFreeInstance) : DecidableRel (Graph i).Adj :=
  fun a b => inferInstanceAs
    (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ i.2.1 ∨ (b.val, a.val) ∈ i.2.1)))

-- The four-cycle `0, 1, 2, 3`, first as an instance, then by the bits of the pairs
-- `03, 02, 01, 13, 12, 23`.
private abbrev cycle : CliqueClawFreeInstance := (4, [(0, 3), (0, 1), (1, 2), (2, 3)], 2)
private def cycleBits : List Bool := [true, false, true, false, true, true]

example : target 2 4 cycleBits = (5, cycle.2.1 ++ [(0, 4), (1, 4), (2, 4), (3, 4)], 3) := by decide

-- The cycle has an edge but no triangle.
example : cliqueDuallyChordalDec (bitEncode (target 2 4 cycleBits)) = true :=
  (accepts_target_iff (by decide)).mpr (by decide)

example : cliqueDuallyChordalDec (bitEncode (target 3 4 cycleBits)) = false :=
  Bool.eq_false_iff.mpr <| (accepts_target_iff (by decide)).not.mpr (by decide)

-- Without the new vertex the cycle is rejected, although it has an edge: it is not dually chordal,
-- since no closed neighbourhood contains every vertex at distance at most two from the first one.
example : CliqueClawFreeFeasible cycle ∧ cliqueDuallyChordalDec (bitEncode cycle) = false := by
  refine ⟨by unfold CliqueClawFreeFeasible; decide, ?_⟩
  simp only [cliqueDuallyChordalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, ⟨σ, h⟩, -⟩, -⟩
  obtain ⟨j, -, -, h⟩ := h (0 : Fin 4)
  have far : ∀ u v : Fin 4, ∃ w z, (w = u ∨ (Graph cycle).Adj u w) ∧
      (z = w ∨ (Graph cycle).Adj w z) ∧ ¬ (z = v ∨ (Graph cycle).Adj v z) := by decide
  obtain ⟨w, z, hw, hz, hn⟩ := far (σ (0 : Fin 4)) (σ j)
  obtain ⟨w, rfl⟩ := σ.surjective w
  obtain ⟨z, rfl⟩ := σ.surjective z
  simp only [σ.injective.eq_iff] at hw hz hn
  exact hn (h w (Fin.zero_le _) hw z (Fin.zero_le _) hz)

-- Karp's graph of the empty formula is empty and `k = 0`: one vertex is a clique of size one.
example : cliqueDuallyChordalDec (bitEncode (target 0 0 [])) = true :=
  (accepts_target_iff rfl).mpr ⟨∅, by simp⟩

-- Input that encodes no formula gives the empty graph and `k = 1`: the bound two exceeds the
-- number of vertices.
example : cliqueDuallyChordalDec (bitEncode (target 1 0 [])) = false :=
  Bool.eq_false_iff.mpr <| (accepts_target_iff rfl).not.mpr (by decide)

end CSLibExtTest.Complexity.NPComplete.CliqueDuallyChordalHardness
