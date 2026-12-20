/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Basic
import MathlibExt.Logic.TreeIterationEqualLevel

/-!
# Tests for the clone equivalences in weak tree iterations

The general equivalence is tested on `Fin 3` with a binary relation and shifted
singleton-naming symbols, and the binary equivalence on `Fin 2`. Both instances
exercise repeated and distinct final letters.

Source: Alex Spelten, Wolfgang Thomas and Sarah Winter, "Trees over infinite structures
and path logics with synchronization", in Proceedings 13th International Workshop on
Verification of Infinite-State Systems (INFINITY 2011), Electronic Proceedings in
Theoretical Computer Science 73, 2011, pp. 20-34, doi:10.4204/EPTCS.73.5, Section 2,
https://arxiv.org/abs/1111.3107v1.
-/

namespace MathlibExtTest.Logic.TreeIterationEqualLevel

open MathlibExt.Logic.TreeIterationEqualLevelWanted
open TreeIteration

-- A word ending in a repeated letter is a clone.
private theorem clone_zero_one_one : Clone ([0, 1, 1] : List (Fin 2)) := ⟨[0], 1, rfl⟩

-- A word ending in two distinct letters is not a clone.
private theorem not_clone_of_ne {M : Type} {a b : M} (hne : a ≠ b) :
    ¬Clone [a, b] := by
  rintro ⟨p, c, h⟩
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
  subst hp
  simp only [List.nil_append] at h
  have hc : a = c ∧ b = c := by simpa using h
  exact hne (hc.1.trans hc.2.symm)

-- The word `[0, 1]` ends in `1`.
private theorem label_one_mid : BinaryLabel 1 [0, 1] :=
  ⟨[0], fun _ => 1, fun _ => rfl, fun _ => rfl⟩

-- The word `[0, 1, 1]` ends in `1`.
private theorem label_one_snoc : BinaryLabel 1 [0, 1, 1] :=
  ⟨[0, 1], fun _ => 1, fun _ => rfl, fun _ => rfl⟩

private def sig3 : AlphabetSignature := ⟨4, fun i => if i = 0 then 2 else 1⟩

private def interp3 : AlphabetInterp sig3 (Fin 3) := fun i f =>
  if i.val = 0 then ∀ j k, f j = f k else ∀ j, (f j).val = i.val - 1

private theorem namesElements_sig3 : NamesElements sig3 interp3 := by
  intro m
  refine ⟨m.succ, ?_, ?_⟩
  · simp [sig3]
  · intro f
    have hpos : m.val + 1 ≠ 0 := by omega
    simp only [interp3, Fin.val_succ, hpos, ↓reduceIte, Nat.add_sub_cancel, Fin.ext_iff]

-- Forward direction of the `M₂` instance on a word ending in a repeated letter.
example : ∃ (m : Fin 2) (u : List (Fin 2)),
    BinaryLabel m u ∧ Child u [0, 1, 1] ∧ BinaryLabel m [0, 1, 1] :=
  ((clone_definable_of_namesElements.{0}).2 ([0, 1, 1] : List (Fin 2))).mp
    clone_zero_one_one

-- Backward direction: the label witnesses determine the clone.
example : Clone ([0, 1, 1] : List (Fin 2)) :=
  ((clone_definable_of_namesElements.{0}).2 ([0, 1, 1] : List (Fin 2))).mpr
    ⟨1, [0, 1], label_one_mid, ⟨1, rfl⟩, label_one_snoc⟩

example : ∃ (m : Fin 3) (u : List (Fin 3)) (i : Fin sig3.k),
    sig3.ar i = 1 ∧
    (∀ f : Fin (sig3.ar i) → Fin 3, interp3 i f ↔ ∀ j, f j = m) ∧
    LiftUnary sig3 interp3 i u ∧ Child u [0, 2, 2] ∧
      LiftUnary sig3 interp3 i [0, 2, 2] :=
  (clone_definable_of_namesElements.1 sig3 (Fin 3) interp3 namesElements_sig3
    ([0, 2, 2] : List (Fin 3))).mp ⟨[0], 2, rfl⟩

example : Clone ([0, 2, 2] : List (Fin 3)) := by
  apply (clone_definable_of_namesElements.1 sig3 (Fin 3) interp3 namesElements_sig3
    ([0, 2, 2] : List (Fin 3))).mpr
  refine ⟨2, [0, 2], (3 : Fin 4), rfl, ?_, ?_, ⟨2, rfl⟩, ?_⟩
  · intro f
    simp [interp3, Fin.ext_iff]
  · exact ⟨[0], fun _ => 2, fun _ => rfl, by simp [interp3]⟩
  · exact ⟨[0, 2], fun _ => 2, fun _ => rfl, by simp [interp3]⟩

example : ¬∃ (m : Fin 3) (u : List (Fin 3)) (i : Fin sig3.k),
    sig3.ar i = 1 ∧
    (∀ f : Fin (sig3.ar i) → Fin 3, interp3 i f ↔ ∀ j, f j = m) ∧
    LiftUnary sig3 interp3 i u ∧ Child u [2, 0] ∧ LiftUnary sig3 interp3 i [2, 0] :=
  fun hex => not_clone_of_ne (by decide)
    ((clone_definable_of_namesElements.1 sig3 (Fin 3) interp3 namesElements_sig3 _).mpr hex)

-- On a word with distinct final letters, no label witnesses exist.
example : ¬∃ (m : Fin 2) (u : List (Fin 2)),
    BinaryLabel m u ∧ Child u [1, 0] ∧ BinaryLabel m [1, 0] :=
  fun hex => not_clone_of_ne (by decide)
    (((clone_definable_of_namesElements.{0}).2 _).mpr hex)

end MathlibExtTest.Logic.TreeIterationEqualLevel
