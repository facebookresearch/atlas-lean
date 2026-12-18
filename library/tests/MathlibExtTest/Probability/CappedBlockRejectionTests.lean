/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CappedBlockRejection
import Mathlib.Tactic.NormNum

open MeasureTheory
open MathlibExt.Probability MathlibExt.Probability.TotalVariationDistance

namespace MathlibExtTest.Probability.CappedBlockRejection

-- Sampling from `Fin 3` reads two bits per block.
example : Nat.clog 2 3 = 2 := by decide

-- The case `m = 1` reads zero-bit blocks.
example : Nat.clog 2 1 = 0 := by decide

-- Blocks are read little-endian: the first bit is the least significant one.
example : Nat.ofDigits 2 (List.ofFn fun i : Fin 2 => (![true, false] i).toNat) = 1 := by
  decide

example : Nat.ofDigits 2 (List.ofFn fun i : Fin 2 => (![false, true] i).toNat) = 2 := by
  decide

-- Client of the refinement for a three-element output space.
example (d : Fin 3) (T : ℕ) :
    totalVariationDist (firstSuccessLaw (uniformBlockAttempt 3) d T)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))) ≤ (1 / 2 : ℝ) ^ T :=
  totalVariationDist_cappedBlockRejection_le.{0}.2 3 (by norm_num) d T

-- The refinement with `m = 1` and the empty budget `T = 0`.
example (d : Fin 1) :
    totalVariationDist (firstSuccessLaw (uniformBlockAttempt 1) d 0)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 1))) ≤ 1 := by
  simpa using totalVariationDist_cappedBlockRejection_le.{0}.2 1 one_pos d 0

/-- Accept every one-bit block and output its bit. -/
private def bitOf : ↥(Finset.univ : Finset (Fin 1 → Bool)) → Bool := fun b => b.1 0

private lemma bitOf_surjective : Function.Surjective bitOf := fun s =>
  ⟨⟨fun _ => s, Finset.mem_univ _⟩, rfl⟩

private lemma card_fiber_bitOf (s : Bool) : Nat.card {b // bitOf b = s} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => ?_⟩, ⟨⟨⟨fun _ => s, Finset.mem_univ _⟩, rfl⟩⟩⟩
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact x.2.trans y.2.symm

-- Client of the general clause with no rejection: one block already has the target law,
-- so a budget of one block gives distance zero.
example (d : Bool) :
    totalVariationDist (firstSuccessLaw (blockRejectionAttempt 1 Finset.univ bitOf) d 1)
      (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) ≤ 0 := by
  have h := totalVariationDist_cappedBlockRejection_le.{0}.1 Bool
    (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) 1 Finset.univ bitOf bitOf_surjective
    (fun s => by
      rw [card_fiber_bitOf, ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
      norm_num [Finset.card_univ]) d 1
  norm_num [Finset.card_univ] at h
  simpa using h

end MathlibExtTest.Probability.CappedBlockRejection
