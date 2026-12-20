/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Radius-two lists in binary perfect one-error-correcting codes

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.1(1)–(3), p. 151.
-/

public section

namespace Cslib.CodingTheory.PerfectCode

open Finset

variable {ι : Type*} [Fintype ι]

private def step [DecidableEq ι] (x : ι → ZMod 2) (i : ι) := Function.update x i (x i + 1)

private lemma dist_split [DecidableEq ι] (x c : ι → ZMod 2) (i : ι) :
    hammingDist x c = (∑ j ∈ univ.erase i, if x j ≠ c j then 1 else 0) +
      (if x i ≠ c i then 1 else 0) := by
  rw [hammingDist, card_filter, sum_erase_add _ _ (mem_univ i)]

private lemma step_dist [DecidableEq ι] (x c : ι → ZMod 2) (i : ι) :
    if x i = c i then hammingDist (step x i) c = hammingDist x c + 1
    else hammingDist (step x i) c + 1 = hammingDist x c := by
  have hsum : (∑ j ∈ univ.erase i, if step x i j ≠ c j then 1 else 0) =
      ∑ j ∈ univ.erase i, if x j ≠ c j then 1 else 0 := by
    apply sum_congr rfl
    intro j hj
    rw [step, Function.update_of_ne (ne_of_mem_erase hj)]
  have bit : ∀ a b : ZMod 2, a + 1 ≠ b ↔ a = b := by decide
  rw [dist_split (step x i) c i, dist_split x c i, hsum]
  by_cases h : x i = c i <;> simp [step, bit, h]

private lemma neighbor_count [DecidableEq ι] {x c : ι → ZMod 2} (hne : x ≠ c) :
    #{i | hammingDist (step x i) c ≤ 1} + (if hammingDist x c ≤ 1 then 1 else 0) =
      if hammingDist x c ≤ 2 then 2 else 0 := by
  have hp := hammingDist_pos.mpr hne
  have test (i : ι) : hammingDist (step x i) c ≤ 1 ↔ hammingDist x c ≤ 2 ∧ x i ≠ c i := by
    have h := step_dist x c i
    by_cases he : x i = c i <;> simp [he] at h ⊢ <;> omega
  by_cases hd : hammingDist x c ≤ 2
  · have hf := filter_congr (s := univ) fun i _ ↦ (test i).trans (and_iff_right hd)
    rw [hf, ← hammingDist, ite_eq_left hd]
    split_ifs <;> omega
  · have hf : ∀ i, ¬hammingDist (step x i) c ≤ 1 := fun i hi ↦ hd ((test i).mp hi).1
    simp [hf, hd, show ¬hammingDist x c ≤ 1 by omega]

/-- **Exact radius-one and radius-two list sizes for a binary perfect code.**
Let $C$ be any set of binary words on a finite set of $n$ coordinates; linearity is not
required. Suppose every received word has a unique codeword at Hamming distance at most one.
The radius-$r$ list of a received word $x$ consists of the codewords differing from $x$ in at
most $r$ positions. Every radius-one list has size one. At radius two a codeword center has
only itself in the list; at any other center the list has size $(n+1)/2$, with exactly $n+1$
equal to twice its size. If the coordinate set is nonempty, a noncodeword center exists, so
the latter value is attained.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.1(1)–(3), p. 151. The exact counts extend the
Hamming-code list bounds in the exercise to every binary perfect one-error-correcting code. -/
theorem radius_two_lists (C : Set (ι → ZMod 2))
    (hp : ∀ x, ∃! c, c ∈ C ∧ hammingDist x c ≤ 1) :
    let L (x : ι → ZMod 2) (r : ℕ) := {c | c ∈ C ∧ hammingDist x c ≤ r}.ncard
    let n := Fintype.card ι
    (∀ x, L x 1 = 1 ∧ (x ∈ C → L x 2 = 1) ∧
      (x ∉ C → 2 * L x 2 = n + 1 ∧ L x 2 = (n + 1) / 2)) ∧
      (Nonempty ι → ∃ x ∉ C, L x 2 = (n + 1) / 2) := by
  classical
  intro L n
  let S := C.toFinset
  have list_eq (x : ι → ZMod 2) (r : ℕ) :
      L x r = (S.filter (fun c ↦ hammingDist x c ≤ r)).card := by
    rw [show L x r = _ from Set.ncard_eq_toFinset_card' _]
    congr 1
    ext c
    simp [S]
  have hone (x : ι → ZMod 2) : (S.filter (fun c ↦ hammingDist x c ≤ 1)).card = 1 := by
    rw [card_eq_one_iff_existsUnique]
    simpa [S] using hp x
  have flip_one (x : ι → ZMod 2) (i : ι) : hammingDist (step x i) x = 1 := by
    simpa only [ite_true, hammingDist_self, zero_add] using step_dist x x i
  have outside (x : ι → ZMod 2) (hx : x ∉ C) : 2 * L x 2 = n + 1 := by
    have hsum := sum_congr (s₁ := S) rfl fun c hc ↦ neighbor_count (x := x) (c := c)
      (fun h ↦ hx (h ▸ Set.mem_toFinset.mp hc))
    rw [sum_add_distrib, sum_boole, Nat.cast_id, hone, sum_ite, sum_const_zero, add_zero,
      sum_const, nsmul_eq_mul, Nat.cast_id, ← list_eq] at hsum
    have hflip : (∑ c ∈ S, #{i | hammingDist (step x i) c ≤ 1}) = n := by
      simp_rw [card_filter]
      rw [sum_comm]
      simp_rw [sum_boole, Nat.cast_id, hone]
      simp [n]
    rw [hflip, mul_comm] at hsum
    exact hsum.symm
  refine ⟨fun x ↦ ⟨(list_eq x 1).trans (hone x), fun hx ↦ ?_, fun hx ↦ ?_⟩, fun hι ↦ ?_⟩
  · rw [list_eq, card_eq_one]
    refine ⟨x, ?_⟩
    ext c
    simp only [mem_filter, S, Set.mem_toFinset, mem_singleton]
    constructor
    · rintro ⟨hc, hd⟩
      by_contra hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have h := step_dist x c i
      rw [ite_eq_right (Ne.symm hi)] at h
      have hnear : hammingDist (step x i) c ≤ 1 := by omega
      exact hne ((hp (step x i)).unique ⟨hc, hnear⟩ ⟨hx, (flip_one x i).le⟩)
    · rintro rfl
      exact ⟨hx, by simp⟩
  · exact ⟨outside x hx, by have := outside x hx; omega⟩
  · obtain ⟨i⟩ := hι
    obtain ⟨c, ⟨hc, _⟩, _⟩ := hp 0
    have hnot : step c i ∉ C := by
      intro hm
      have he := (hp (step c i)).unique ⟨hm, by simp⟩ ⟨hc, (flip_one c i).le⟩
      have h := flip_one c i
      rw [he, hammingDist_self] at h
      omega
    refine ⟨step c i, hnot, ?_⟩
    have := outside (step c i) hnot
    omega

end Cslib.CodingTheory.PerfectCode
