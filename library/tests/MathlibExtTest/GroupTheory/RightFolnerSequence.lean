/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import MathlibExt.GroupTheory.RightFolnerSequence

/-! Concrete right-translation and boundary checks in a noncommutative finite group. -/

namespace RightFolnerTest

open RightFolner

private abbrev G := Equiv.Perm (Fin 3)
private def s : G := Equiv.swap 0 1
private def t : G := Equiv.swap 1 2

private theorem translate_singleton (g h : G) : translate {g} h = {g * h} := by
  simp [translate]

example : translate {s} t = {s * t} := translate_singleton s t

-- Left and right translation yield distinct images for these two transpositions.
example : translate {s} t ≠ {t * s} := by
  rw [translate_singleton]
  intro h
  have h0 := congrArg (fun g : G ↦ g 0) (Finset.singleton_inj.mp h)
  exact (by decide : (s * t) 0 ≠ (t * s) 0) h0

example : boundaryRatio {s} t = 2 := by
  have hs : s ≠ s * t := by
    intro h
    exact (by decide : s 1 ≠ (s * t) 1) (congrArg (fun g : G ↦ g 1) h)
  have hd : ({s} : Finset G) \ {s * t} = {s} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨And.left, fun hx ↦ ⟨hx, fun ht ↦ hs (hx.symm.trans ht)⟩⟩
  rw [boundaryRatio_eq_two_mul, translate_singleton, hd]
  norm_num

example : IsRightFolnerSequence (fun _ : ℕ ↦ (Finset.univ : Finset G)) :=
  isRightFolnerSequence_univ

example : ¬ IsRightFolnerSequence (fun _ : ℕ ↦ (∅ : Finset G)) := by
  intro h
  simpa using h.1 0

end RightFolnerTest
