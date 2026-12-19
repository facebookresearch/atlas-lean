/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Odd minimum distance and the binary parity extension

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.7(2), pp. 24–25.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.ParityExtension

open Finset

/-- **Binary parity extension.** Retain the original $n$ bits, then append their sum modulo
two, giving an $(n+1)$-bit word of even weight.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.7(2), pp. 24–25, for the binary code extension
problem; this definition selects the parity construction. -/
def extend {n : ℕ} (x : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 := Fin.snoc x (∑ i, x i)

private lemma extend_injective (n : ℕ) : Function.Injective (@extend n) := by
  intro x y h
  funext i
  simpa [extend] using congrFun h i.castSucc

private lemma cast_hammingDist {n : ℕ} (x y : Fin n → ZMod 2) :
    (hammingDist x y : ZMod 2) = (∑ i, x i) - ∑ i, y i := by
  rw [hammingDist, card_filter, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h (a b : ZMod 2) : (((if a ≠ b then 1 else 0 : ℕ) : ZMod 2)) = a - b := by
    revert a b; decide
  exact h _ _

private lemma dist_extend {n : ℕ} (x y : Fin n → ZMod 2) :
    hammingDist (extend x) (extend y) =
      hammingDist x y + if Even (hammingDist x y) then 0 else 1 := by
  have h : Even (hammingDist x y) ↔ (∑ i, x i) = ∑ i, y i := by
    rw [← ZMod.natCast_eq_zero_iff_even, cast_hammingDist, sub_eq_zero]
  have he (u v : Fin (n + 1) → ZMod 2) : hammingDist u v =
      ∑ i : Fin (n + 1), (if u i = v i then (0 : ℕ) else 1) := by
    unfold hammingDist; rw [Finset.card_filter]; simp only [ite_not]
  rw [he, Fin.sum_univ_castSucc]
  have hdist : hammingDist x y = ∑ i, (if x i = y i then (0 : ℕ) else 1) := by
    unfold hammingDist; rw [Finset.card_filter]; simp only [ite_not]
  by_cases hp : Even (hammingDist x y)
  · rw [ite_eq_left hp, hdist]
    simp [extend, h.mp hp]
  · have hn := mt h.mpr hp
    rw [ite_eq_right hp, hdist]
    simp [extend, hn]

/-- **Raising an odd minimum distance by one.** For a binary code of odd minimum distance
$d$, extending every word by a parity bit preserves the number of codewords and gives
minimum distance exactly $d+1$. The code need not be linear.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.7(2), pp. 24–25. -/
theorem extend_odd_minimumDistance {n d : ℕ} (C : Finset (Fin n → ZMod 2)) (hd : Odd d)
    (hmin : IsLeast {v | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = v} d) :
    let C' := C.image extend
    C'.card = C.card ∧ IsLeast {v | ∃ x ∈ C', ∃ y ∈ C', x ≠ y ∧ hammingDist x y = v} (d + 1) := by
  classical
  intro C'
  have hodd : ¬ Even d := by rcases hd with ⟨j, hj⟩; rintro ⟨i, hi⟩; omega
  refine ⟨card_image_of_injective C (extend_injective n), ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, hxy, he⟩ := hmin.1
    exact ⟨extend x, mem_image_of_mem _ hx, extend y, mem_image_of_mem _ hy,
      (extend_injective n).ne hxy, by simp [dist_extend, he, hodd]⟩
  · rintro v ⟨_, ha, _, hb, hne, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    have hle := hmin.2 ⟨x, hx, y, hy, fun h ↦ hne (congrArg extend h), rfl⟩
    rw [dist_extend]
    rcases eq_or_lt_of_le hle with he | h
    · simp [← he, hodd]
    · omega

end MathlibExt.Combinatorics.Coding.ParityExtension
