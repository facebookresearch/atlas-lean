/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sequence.WordAlignment
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Basic

/-! Complete word fibers for paired input, and tests of the limits of error correction. -/

namespace Cslib.MachineLearning.Tokenization.Tests

private abbrev Key := Fin 2 × ℕ

-- Paired input following Devlin et al., Fig. 2, with the last word split into two pieces.
-- Score the first word from each sequence and the whole last word of the second.
private def tokens : Fin 11 → Option Key :=
  ![none, some (0,0), some (0,1), some (0,2), some (0,3), none, some (1,0), some (1,1),
    some (1,2), some (1,2), none]

private def words : Fin 3 → Key := ![(0,0), (1,0), (1,2)]

private theorem inj : Function.Injective words := by decide
private theorem nonemptyBlock : ∀ k, ∃ i, tokens i = some (words k) := by decide
private theorem ordered : ∀ k l : Fin 3, k.val + 1 = l.val →
    ∀ i j : Fin 11, tokens i = some (words k) → tokens j = some (words l) → i < j := by decide

private noncomputable def aligned := wordAlignment (by decide : 1 ≤ 3) tokens words words
  (Equiv.refl _) (fun _ => rfl) inj nonemptyBlock ordered

example : aligned.val.1 0 = {1} ∧ aligned.val.1 1 = {6} ∧ aligned.val.1 2 = {8, 9} ∧
    aligned.val.2 2 = 8 := by
  have block (k : Fin 3) : aligned.val.1 k = Finset.univ.filter (fun i => tokens i = some (words k)) :=
    Finset.ext fun i => (aligned.property.1 k i).trans (by simp)
  obtain ⟨ne, _, first, _⟩ := aligned.property.2
  have b : aligned.val.1 2 = {8, 9} := (block 2).trans (by decide)
  refine ⟨(block 0).trans (by decide), (block 1).trans (by decide), b, ?_⟩
  rw [first]
  simp [b]

-- Input occurrence order need not be gold reading order. Reversing the first two
-- supplied word keys still puts the two sequence-local zero words in different blocks.
private def swapInputs : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

example : let input := words ∘ swapInputs
    let A := wordAlignment (by decide : 1 ≤ 3) tokens input words swapInputs (fun _ => rfl)
      inj nonemptyBlock ordered
    A.val.1 0 = {1} ∧ A.val.1 1 = {6} ∧ A.val.1 2 = {8, 9} := by
  intro _ A
  have eq (k : Fin 3) : A.val.1 k = Finset.univ.filter (fun i => tokens i = some (words k)) :=
    Finset.ext fun i => (A.property.1 k i).trans (by simp)
  exact ⟨(eq 0).trans (by decide), (eq 1).trans (by decide), (eq 2).trans (by decide)⟩

-- With no scored words even a present token key has no owner.
example (key : Key) : scoredOwner (fun x : Fin 0 => x.elim0 : Fin 0 → Key) (some key) = none := by
  cases scoredOwner (fun x : Fin 0 => x.elim0 : Fin 0 → Key) (some key) with
  | none => rfl
  | some i => exact i.elim0

-- For an uneven split the Hamming distance is not the number of changed words.
-- In particular neither the special boundary nor the unscored word is a changed label.
private def owner : Fin 6 → Option (Fin 2) := ![none, some 0, some 0, none, some 1, none]

example : hammingDist (repeatWordLabels owner ![false, false])
    (repeatWordLabels owner ![true, false]) = 2 ∧
    hammingDist (repeatWordLabels owner ![false, false])
      (repeatWordLabels owner ![false, true]) = 1 := by decide

-- Sharpness at a tie: one observed false and one observed true are at distance one
-- from each of the two possible repetitions on a size-two block.
example : let o : Fin 2 → Option Unit := fun _ => some ()
    let received : Fin 2 → Option Bool := ![some false, some true]
    hammingDist received (repeatWordLabels o (fun _ => false)) = 1 ∧
      hammingDist received (repeatWordLabels o (fun _ => true)) = 1 := by decide

-- With three positions in the smallest block, one arbitrary corrupted token still leaves
-- at most one compatible word labeling. Here one token position is not scored at all.
example (z : Fin 4 → Option Bool) (f g : Unit → Bool) :
    let o : Fin 4 → Option Unit := ![some (), none, some (), some ()]
    hammingDist z (repeatWordLabels o f) ≤ 1 → hammingDist z (repeatWordLabels o g) ≤ 1 → f = g := by
  intro o
  exact (unique_recovery_iff_block_size (L := Bool) o 1).mpr (by decide) z f g

-- A missing word really has minimum distance zero: labelings can differ without any
-- token-level disagreement if the differing word does not occur.
example : let o : Fin 2 → Option Bool := fun _ => some false
    hammingDist (repeatWordLabels o (fun _ => false)) (repeatWordLabels o id) = 0 := by decide

end Cslib.MachineLearning.Tokenization.Tests
