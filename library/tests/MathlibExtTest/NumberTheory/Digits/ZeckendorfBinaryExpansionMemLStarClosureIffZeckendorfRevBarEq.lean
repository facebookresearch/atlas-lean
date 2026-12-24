/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionMemLStarClosureIffZeckendorfRevBarEq

/-!
# Tests for fixed points of barred reversal

Check ordinary block sums, a maximal tail after a finite prefix, and the alternatives
for a fixed point outside the ordinary collection.
-/

open MetaMathlibExt

variable {L L' : List ℕ} (hp : IsPeriodicZeckendorfPair L L')
    {x : ℕ → ℕ} (hx : x ∈ lStarCollection L')

include hp hx

example {I : Set (ℕ × ℕ)} (h : IsLStarBlockSum L I x) :
    zeckendorfRevBar L x = x :=
  (mem_lStarClosure_iff_zeckendorfRevBar_eq hp hx).mp (Or.inl ⟨hx.1, I, h⟩)

example {b : ℕ} {I : Set (ℕ × ℕ)}
    (h : IsLStarBlockSum L I (fun i => if i < b then x i else 0))
    (hb : ∀ p ∈ I, p.2 < b) (ht : ∀ i, b ≤ i → x i = maxLStarBlock L b i) :
    zeckendorfRevBar L x = x :=
  (mem_lStarClosure_iff_zeckendorfRevBar_eq hp hx).mp (Or.inr ⟨b, I, h, hb, ht⟩)

example (hf : zeckendorfRevBar L x = x) (hn : x ∉ lStarCollection L) :
    ∃ b, ∀ i, b ≤ i → x (i + L.length) = x i := by
  rcases (mem_lStarClosure_iff_zeckendorfRevBar_eq hp hx).mpr hf with h | ⟨b, _, _, _, ht⟩
  · exact (hn h).elim
  refine ⟨b, fun i hi => ?_⟩
  rw [ht i hi, ht _ (by omega), maxLStarBlock_of_le hi, maxLStarBlock_of_le (by omega),
    show i + L.length - b = i - b + L.length by omega, Nat.add_mod_right]

example (hn : x ∉ lStarClosure L) : ∃ i, zeckendorfRevBar L x i ≠ x i :=
  Function.ne_iff.mp (mt (mem_lStarClosure_iff_zeckendorfRevBar_eq hp hx).mpr hn)

omit hx in
example (hm : maxLStarBlock L 0 ∈ lStarCollection L') :
    zeckendorfRevBar L (maxLStarBlock L 0) = maxLStarBlock L 0 := by
  apply (mem_lStarClosure_iff_zeckendorfRevBar_eq hp hm).mp
  exact Or.inr ⟨0, ∅, by simp [IsLStarBlockSum], by simp, fun _ _ => rfl⟩
