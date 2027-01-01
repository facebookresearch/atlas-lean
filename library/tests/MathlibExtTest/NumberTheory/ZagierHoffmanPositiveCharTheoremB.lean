/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZagierHoffmanPositiveCharTheoremB
import Mathlib.Algebra.Field.ZMod

namespace MathlibExtTest.NumberTheory.ZagierHoffmanPositiveCharTheoremB

open MathlibExt.NumberTheory.ZagierHoffmanPositiveCharWanted.ZagierHoffmanPositiveChar
open RatFunc

open scoped Classical in
example (c : RatFunc (ZMod 3)) (hc : c ≠ 0) :
    c • ζ_A (ZMod 3) (fun _ : Fin 2 ↦ 1) ≠ 0 := by
  have hm : ζ_A (ZMod 3) (fun _ : Fin 2 ↦ 1) ∈ 𝒯0 (ZMod 3) 2 := by
    apply Set.mem_iUnion.mpr
    refine ⟨2, fun _ ↦ 1, ⟨?_, ?_⟩, rfl⟩
    · change ∑ _ : Fin 2, (1 : ℕ) = 2
      simp
    · intro i
      simp [Nat.card_eq_fintype_card]
  exact smul_ne_zero hc ((theorem_B (ZMod 3) 2).1.ne_zero ⟨_, hm⟩)

open scoped Classical in
example : 1 ≤ Module.rank (RatFunc (ZMod 2)) (𝒵 (ZMod 2) 2) := by
  let z := ζ_A (ZMod 2) (fun _ : Fin 2 ↦ 1)
  have hset : 𝒯0 (ZMod 2) 2 = {z} := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, s, ⟨hw, hs⟩, rfl⟩ := Set.mem_iUnion.mp hx
      have hone (i) : s i = 1 := by
        have hlt : (s i : ℕ) < 2 := by simpa [Nat.card_eq_fintype_card] using hs i
        apply Subtype.ext
        have := (s i).pos
        change (s i : ℕ) = 1
        omega
      have he : (r : ℕ) = 2 := calc
        _ = ∑ _ : Fin r, (1 : ℕ) := by simp
        _ = ∑ i, (s i : ℕ) := Finset.sum_congr rfl fun i _ ↦ by rw [hone]; rfl
        _ = 2 := hw
      obtain ⟨r, hr⟩ := r
      change r = 2 at he
      subst r
      simp [z, funext hone]
    · rintro rfl
      apply Set.mem_iUnion.mpr
      refine ⟨2, fun _ ↦ 1, ⟨?_, ?_⟩, rfl⟩
      · change ∑ _ : Fin 2, (1 : ℕ) = 2
        simp
      · intro i
        simp [Nat.card_eq_fintype_card]
  have hb := (theorem_B (ZMod 2) 2).2
  rw [show ((2 : ℕ+) : ℕ) = 2 from rfl, hset, Set.ncard_singleton, Nat.cast_one] at hb
  exact hb

end MathlibExtTest.NumberTheory.ZagierHoffmanPositiveCharTheoremB
