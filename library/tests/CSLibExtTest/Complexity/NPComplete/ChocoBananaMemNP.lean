/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChocoBananaMemNP

/-!
# CHOCO BANANA membership tests

A one-cell grid distinguishes a correct clue from an oversized one. Check also a missing
corner, a ragged grid and an undecodable input.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChocoBananaMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChocoBanana

private theorem singleton_yes : chocoBananaDec (bitEncode [[(1 : ℕ)]]) = true := by
  classical
  simp only [chocoBananaDec, bitDecode_bitEncode, decide_eq_true_eq]
  have ha (p : Fin 1 × Fin 1) : area (fun _ => true) p = {p} := by
    ext q
    rw [Subsingleton.elim q p]
    exact iff_of_true rfl rfl
  have hr (p : Fin 1 × Fin 1) : IsRectangle (area (fun _ => true) p) := by
    rw [ha]
    refine ⟨p.1, p.1, p.2, p.2, le_rfl, le_rfl, ?_⟩
    ext q
    rw [Subsingleton.elim q p]
    simp
  have hn (p : Fin 1 × Fin 1) : (area (fun _ => true) p).ncard = clue [[1]] p := by
    obtain rfl := Subsingleton.elim p (0, 0)
    rw [ha, Set.ncard_singleton]
    rfl
  exact ⟨by simp [WellFormed, rows, cols], fun _ => true, fun p _ => hr p,
    fun _ h => by contradiction, fun p _ => hn p⟩

private theorem singleton_no : chocoBananaDec (bitEncode [[(2 : ℕ)]]) = false := by
  classical
  simp only [chocoBananaDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, b, -, -, hc⟩
  let p : Fin 1 × Fin 1 := (0, 0)
  have he : (area b p).ncard = 2 := hc p (by decide)
  have hl : (area b p).ncard ≤ 1 := by
    exact (area b p).ncard_le_card.trans (by change Nat.card (Fin 1 × Fin 1) ≤ 1; simp)
  omega

-- An L-shaped set of three cells cannot be a black area.
example : ¬ IsRectangle ({p : Fin 2 × Fin 2 | p ≠ (1, 1)}) := by
  rintro ⟨r, s, c, d, -, -, he⟩
  have h₁ := (Set.ext_iff.mp he (0, 1)).mp (by decide)
  have h₂ := (Set.ext_iff.mp he (1, 0)).mp (by decide)
  exact (Set.ext_iff.mp he (1, 1)).mpr ⟨h₂.1, h₂.2.1, h₁.2.2⟩ rfl

example : chocoBananaDec (bitEncode [[(0 : ℕ)], []]) = false := by
  classical
  simp [chocoBananaDec, WellFormed, rows, cols]

example : chocoBananaDec [true] = false := by
  have h : bitDecode (α := ChocoBananaInstance) [true] = none := rfl
  simp [chocoBananaDec, h]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode [[(1 : ℕ)]]).length ∧
      R (bitEncode [[(1 : ℕ)]], w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode [[(2 : ℕ)]]).length →
      R (bitEncode [[(2 : ℕ)]], w) = false := by
  obtain ⟨p, R, hR, he⟩ := chocoBanana_mem_NP
  refine ⟨p, R, hR, (he _).mp singleton_yes, fun w hw => ?_⟩
  by_contra! hv
  have := (he _).mpr ⟨w, hw, by simpa using hv⟩
  simp [singleton_no] at this

end CSLibExtTest.Complexity.NPComplete.ChocoBananaMemNP
