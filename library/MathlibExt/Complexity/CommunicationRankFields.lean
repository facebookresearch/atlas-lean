/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Algebra.Field.ZMod
import MathlibExt.LinearAlgebra.Matrix.RankMinors

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Matrix Protocol

private lemma transfer {X Y : Type*} [Finite X] [Fintype Y] (Z : Matrix X Y ℤ)
    (K L : Type) [Field K] [Field L] (h : ∀ a : ℤ, (a : K) ≠ 0 → (a : L) ≠ 0) :
    (Z.map (Int.castRingHom K)).rank ≤ (Z.map (Int.castRingHom L)).rank := by
  obtain ⟨r, c, hdet⟩ := (Z.map (Int.castRingHom K)).isGreatest_rank_minors.1
  apply le_rank_of_det_submatrix_ne_zero _ r c
  rw [← RingHom.map_det_submatrix] at hdet ⊢
  exact h _ hdet

private lemma castBool {X Y : Type*} (f : X → Y → Bool) (F : Type) [Field F] :
    (commMatrix ℤ f).map (Int.castRingHom F) = commMatrix F f := by
  ext x y; cases h : f x y <;> simp [commMatrix,Matrix.map_apply,h]

private lemma up {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y → Bool)
    (K L : Type) [Field K] [Field L] [CharZero L] :
    (commMatrix K f).rank ≤ (commMatrix L f).rank := by
  simpa only [castBool] using transfer (commMatrix ℤ f) K L
    (fun a h => Int.cast_ne_zero.mpr (fun eq => h (by simp [eq])))

/-- **Changing the field of a communication matrix.** Give a finite Boolean matrix the entries
zero and one in each of three fields. The rational and real ranks coincide; the rank over the
field of two elements cannot exceed their common value.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified).
The statement and proof here are this formalization’s own. -/
theorem communication_rank_fields {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y → Bool) :
    (commMatrix ℚ f).rank = (commMatrix ℝ f).rank ∧
      (commMatrix (ZMod 2) f).rank ≤ (commMatrix ℝ f).rank := by
  exact ⟨le_antisymm (up f ℚ ℝ) (up f ℝ ℚ),up f (ZMod 2) ℝ⟩

end MathlibExt.Computability.CommunicationComplexity
