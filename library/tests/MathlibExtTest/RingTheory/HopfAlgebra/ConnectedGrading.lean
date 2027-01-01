/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.Rat
import MathlibExt.RingTheory.HopfAlgebra.ConnectedGrading

/-!
# Connected gradings of the rationals over themselves

* The grading of `ℚ`, as a Hopf algebra over itself, concentrated in degree `0` is connected.
* The family with every piece equal to `ℚ` is not a connected grading: `1` lies in degree `1`
  and has counit `1`.
-/

open HopfAlgebra

example : IsConnectedGrading (k := ℚ) (H := ℚ) (fun n => if n = 0 then ⊤ else ⊥) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · intro i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [Submodule.disjoint_def]
        intro a _ ha
        have : (⨆ j, ⨆ (_ : j ≠ 0), (if j = 0 then ⊤ else ⊥ : Submodule ℚ ℚ)) = ⊥ :=
          le_bot_iff.mp (iSup₂_le fun j hj => by simp [hj])
        rw [this] at ha
        simpa using ha
      · simp [hi.ne']
    · exact eq_top_iff.mpr (le_iSup_of_le 0 (by simp))
  · exact fun a b h => h
  · ext a
    simp
  · refine ⟨fun i j a b ha hb => ?_⟩
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [hi, hj]
      · simp only [hj, ↓reduceIte, Submodule.mem_bot] at hb
        simp [hb]
    · simp only [hi, ↓reduceIte, Submodule.mem_bot] at ha
      simp [ha]
  · intro n a ha
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine Submodule.mem_iSup_of_mem (0, 0) (Submodule.mem_iSup_of_mem (by simp) ?_)
      refine ⟨(⟨1, by simp⟩ : (if (0 : ℕ) = 0 then ⊤ else ⊥ : Submodule ℚ ℚ)) ⊗ₜ
        (⟨a, by simp⟩ : (if (0 : ℕ) = 0 then ⊤ else ⊥ : Submodule ℚ ℚ)), ?_⟩
      simp
    · simp only [hn.ne', ↓reduceIte, Submodule.mem_bot] at ha
      simp [ha]
  · intro n hn a ha
    simp only [hn.ne', ↓reduceIte, Submodule.mem_bot] at ha
    simp [ha]

example : ¬ IsConnectedGrading (k := ℚ) (H := ℚ) (fun _ => ⊤) := by
  rintro ⟨-, -, -, -, -, h⟩
  have := h 1 one_pos 1 Submodule.mem_top
  simp at this
