/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SliceRank
import Mathlib.Algebra.Field.Rat

/-!
# Tests for the slice rank

A single slice of each of the three kinds, the zero array, and the diagonal array on three points,
whose slice rank is exactly three.
-/

namespace MathlibExtTest.LinearAlgebra.SliceRank

open MathlibExt.LinearAlgebra.SliceRank

-- The zero array has slice rank zero.
example : HasSliceRankAtMost (fun _ _ _ : Fin 3 => (0 : ℚ)) 0 :=
  ⟨0, 0, 0, le_rfl, 0, 0, 0, 0, 0, 0, fun _ _ _ => by simp⟩

-- One slice, for each choice of the separated variable.
example (f : Fin 3 → ℚ) (g : Fin 3 → Fin 3 → ℚ) :
    HasSliceRankAtMost (fun x y z => f x * g y z) 1 :=
  ⟨1, 0, 0, le_rfl, fun _ => f, fun _ => g, 0, 0, 0, 0, fun _ _ _ => by simp⟩

example (f : Fin 3 → ℚ) (g : Fin 3 → Fin 3 → ℚ) :
    HasSliceRankAtMost (fun x y z => f y * g x z) 1 :=
  ⟨0, 1, 0, le_rfl, 0, 0, fun _ => f, fun _ => g, 0, 0, fun _ _ _ => by simp⟩

example (f : Fin 3 → ℚ) (g : Fin 3 → Fin 3 → ℚ) :
    HasSliceRankAtMost (fun x y z => f z * g x y) 1 :=
  ⟨0, 0, 1, le_rfl, 0, 0, 0, 0, fun _ => f, fun _ => g, fun _ _ _ => by simp⟩

-- The diagonal array on three points has slice rank exactly three.
example : sliceRank (fun i j k : Fin 3 => if i = j ∧ j = k then (1 : ℚ) else 0) = 3 := by
  refine le_antisymm (sliceRank_le_iff.2 ?_) ?_
  · simpa using hasSliceRankAtMost_card
      (fun i j k : Fin 3 => if i = j ∧ j = k then (1 : ℚ) else 0)
  · simpa using card_le_of_hasSliceRankAtMost (d := fun _ : Fin 3 => (1 : ℚ))
      (fun _ => one_ne_zero) (sliceRank_le_iff.1 le_rfl)

end MathlibExtTest.LinearAlgebra.SliceRank
