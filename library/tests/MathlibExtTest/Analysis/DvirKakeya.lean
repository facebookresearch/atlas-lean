/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.DvirKakeya
public import MathlibExt.Combinatorics.FraserKakeya
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

namespace MathlibExtTest.Analysis.DvirKakeya

open MathlibExt.Analysis.DvirKakeyaWanted.Analysis.DvirKakeya
open MathlibExt.Combinatorics.FraserKakeyaWanted.Combinatorics.FraserKakeyaProblem

public instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Every Kakeya set in the plane over `ZMod 5` has at least ten points. -/
public theorem card_ge_ten_of_kakeya (K : Finset (Space (ZMod 5) 2))
    (hK : IsKakeya (K : Set (Space (ZMod 5) 2))) :
    10 ≤ K.card := by
  obtain ⟨C, -, hC⟩ := dvir_kakeya_bound (d := 2) (by decide)
  have h := (hC (ZMod 5) K hK).2
  rw [ZMod.card] at h
  have h10 : Nat.choose (5 + 2 - 2) 2 = 10 := by decide
  rw [h10] at h
  exact h

/-- The constant bound over `ZMod 5`: some `C > 0` with `C * 25 ≤ |K|` for every Kakeya `K`. -/
public theorem exists_const_bound_zmod5_plane :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Finset (Space (ZMod 5) 2),
      IsKakeya (K : Set (Space (ZMod 5) 2)) → C * 25 ≤ K.card := by
  obtain ⟨C, hCpos, hC⟩ := dvir_kakeya_bound (d := 2) (by decide)
  refine ⟨C, hCpos, fun K hK => ?_⟩
  have h := (hC (ZMod 5) K hK).1
  rw [ZMod.card] at h
  have h25 : ((5 : ℕ) : ℝ) ^ 2 = 25 := by norm_num
  rw [h25] at h
  exact h

end MathlibExtTest.Analysis.DvirKakeya
