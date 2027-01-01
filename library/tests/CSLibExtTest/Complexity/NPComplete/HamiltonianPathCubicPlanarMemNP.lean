/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.HamiltonianPathCubicPlanarMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatFrames

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicPlanar
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRegular (linked linked_iff)

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicPlanarMemNP

-- The path and both rank tables together certify the complete graph on four vertices.
private abbrev four : HamiltonianPathUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

private def order (i : Fin 4) : ℕ := if i.val = 0 then 0 else 4 - i.val

example : verify (bitEncode four, witness [0, 1, 2, 3] Fin.val order) = true := by
  classical
  simp only [verify, witness, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode,
    Option.isSome_some, Bool.true_and]
  apply (check_iff (bitDecode_bitEncode four)
    (bitDecode_bitEncode (([0, 1, 2, 3] : List (Fin 4)).map Fin.val)) _ _).mpr
  simp only [rank_ofFn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold WellFormed; decide
  · unfold enumeration; decide
  · decide
  · have ha : ∀ v u : Fin 4, v ≠ u → linked four.2 v u = true := by decide
    intro v
    have h : (Graph four).IsUniversal v := fun u hu => (linked_iff (i := four) v u).mp (ha v u hu)
    simpa [four] using ((Graph four).degree_eq_card_sub_one v).mpr h
  · refine ⟨Fin.val_injective, ?_, ?_⟩
    · unfold Function.Injective; decide
    · have ht : ∀ a b c d : Fin 4, a.val < c.val → c.val < b.val →
          order c < max (order a) (order b) → order d ≤ max (order a) (order b) := by decide
      exact fun a b c d _ _ => ht a b c d

-- The very same graph and path fail with left-to-right insertion: 02 hides 1 from 3.
example : verify (bitEncode four, witness (n := 4) [0, 1, 2, 3] Fin.val Fin.val) ≠ true := by
  simp only [verify, witness, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode,
    Option.isSome_some, Bool.true_and]
  intro h
  have vis := ((check_iff (bitDecode_bitEncode four)
    (bitDecode_bitEncode (([0, 1, 2, 3] : List (Fin 4)).map Fin.val)) _ _).mp h).2.2.2.2
  simp only [rank_ofFn] at vis
  have bad := @vis.2.2 0 2 1 3 ((linked_iff (i := four) ..).mp (by decide))
    ((linked_iff (i := four) ..).mp (by decide)) (by decide) (by decide) (by decide)
  exact (by decide : ¬(3 : Fin 4).val ≤ max (0 : Fin 4).val (2 : Fin 4).val) bad

-- A path need not return to its starting vertex; both orientations of an edge count.
private def pathInput : ℕ × List (ℕ × ℕ) := (3, [(1, 0), (1, 2)])

example : chain (bitEncode pathInput) (bitEncode ([0, 1, 2] : List ℕ)) = true := by
  rw [chain_iff (bitDecode_bitEncode pathInput) (bitDecode_bitEncode _) (by decide)]
  decide

example : chain (bitEncode pathInput) (bitEncode ([1, 0, 2] : List ℕ)) ≠ true := by
  rw [Ne, chain_iff (bitDecode_bitEncode pathInput) (bitDecode_bitEncode _) (by decide)]
  decide

-- A missing rank defaults to zero and collides with an actual zero rank.
example : quad [] (bitEncode ([0] : List ℕ)) (bitEncode ([0, 1] : List ℕ))
    (bitEncode (0 : ℕ)) (bitEncode (1 : ℕ)) [] [] = false := by decide

example : verify ([], []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicPlanarMemNP
