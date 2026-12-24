/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Local obstructions to unique majority ancestry

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance between finite words. The
ancestry criterion for a three-site smoother on an integer-indexed tape is local.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RigidMajorityTapePreimages

private def vote (a b c : Bool) := (a && b) || (a && c) || (b && c)

/-- **Parallel majority update on a two-sided bit tape.**
At every integer site read the previous bits at that site and its immediate neighbors.
The new bit is true precisely when at least two of the three reads are true.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan's relative distance concerns finite words. This smoothing
map on integer sites is defined here. -/
def smooth (x : ℤ → Bool) (i : ℤ) := (x (i-1) && x i) || (x (i-1) && x (i+1)) || (x i && x (i+1))

private theorem val (x : ℤ → Bool) (i : ℤ) : smooth x i = vote (x (i-1)) (x i) (x (i+1)) := rfl

private def block (y : ℤ → Bool) (c : ℤ) (v : Bool) (l u : ℤ) :=
  ∀ k : ℤ, l ≤ k → k ≤ u → y (c+k) = v

private theorem local_bits : ∀ (a b c d e f g h i : Bool),
    vote (vote b c d) (vote c d e) (vote d e f) = (vote c d e) →
    vote (vote c d e) (vote d e f) (vote e f g) = (vote d e f) →
    vote (vote d e f) (vote e f g) (vote f g h) = (vote e f g) →
    e ≠ (vote d e f) →
    ((vote b c d) = (vote d e f) ∧
      (vote c d e) = (vote d e f) ∧
      (vote e f g) = (vote d e f) ∧
      (vote f g h) = (vote d e f)) ∨
    ((vote b c d) = (vote d e f) ∧
      (vote c d e) = (vote d e f) ∧
      (vote e f g) = !(vote d e f) ∧
      (vote f g h) = !(vote d e f) ∧
      (vote g h i) = !(vote d e f)) ∨
    ((vote a b c) = !(vote d e f) ∧
      (vote b c d) = !(vote d e f) ∧
      (vote c d e) = !(vote d e f) ∧
      (vote e f g) = (vote d e f) ∧
      (vote f g h) = (vote d e f)) := by
  intro a b c d e f g h i
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> cases i <;> decide

private theorem neighborhood (x y : ℤ → Bool) (same : smooth x = y) (fixed : smooth y = y)
    (c : ℤ) (ne : x c ≠ y c) : (block y c (y c) (-2) 2) ∨
      (block y c (y c) (-2) 0 ∧ block y c (!(y c)) 1 3) ∨
      (block y c (!(y c)) (-3) (-1) ∧ block y c (y c) 0 2) := by
  have y0 : y (c+(-3)) = vote (x (c+(-4))) (x (c+(-3))) (x (c+(-2))) := by
    rw [← same, val]; congr 2 <;> omega
  have y1 : y (c+(-2)) = vote (x (c+(-3))) (x (c+(-2))) (x (c+(-1))) := by
    rw [← same, val]; congr 2 <;> omega
  have y2 : y (c+(-1)) = vote (x (c+(-2))) (x (c+(-1))) (x (c+(0))) := by
    rw [← same, val]; congr 2 <;> omega
  have y3 : y (c+(0)) = vote (x (c+(-1))) (x (c+(0))) (x (c+(1))) := by
    rw [← same, val]; congr 2 <;> omega
  have y4 : y (c+(1)) = vote (x (c+(0))) (x (c+(1))) (x (c+(2))) := by
    rw [← same, val]; congr 2 <;> omega
  have y5 : y (c+(2)) = vote (x (c+(1))) (x (c+(2))) (x (c+(3))) := by
    rw [← same, val]; congr 2 <;> omega
  have y6 : y (c+(3)) = vote (x (c+(2))) (x (c+(3))) (x (c+(4))) := by
    rw [← same, val]; congr 2 <;> omega
  have s2 : vote (y (c+(-2))) (y (c+(-1))) (y (c+(0))) = y (c+(-1)) := by
    have h := congrFun fixed (c+(-1)); rw [val] at h
    convert h using 3 <;> omega
  have s3 : vote (y (c+(-1))) (y (c+(0))) (y (c+(1))) = y (c+(0)) := by
    have h := congrFun fixed (c+(0)); rw [val] at h
    convert h using 3 <;> omega
  have s4 : vote (y (c+(0))) (y (c+(1))) (y (c+(2))) = y (c+(1)) := by
    have h := congrFun fixed (c+(1)); rw [val] at h
    convert h using 3 <;> omega
  have z := local_bits (x (c+(-4))) (x (c+(-3))) (x (c+(-2))) (x (c+(-1)))
    (x (c+(0))) (x (c+(1))) (x (c+(2))) (x (c+(3))) (x (c+(4)))
  simp only [← y0, ← y1, ← y2, ← y3, ← y4, ← y5, ← y6] at z
  have z := z s2 s3 s4 (by simpa only [add_zero] using ne)
  simp only [add_zero] at z
  rcases z with z | z | z
  · left; intro k lo hi; interval_cases k <;> simp_all
  · right; left; constructor <;> intro k lo hi <;> interval_cases k <;> simp_all
  · right; right; constructor <;> intro k lo hi <;> interval_cases k <;> simp_all

private theorem bump (y : ℤ → Bool) (fixed : smooth y = y) (c : ℤ)
    (one : block y c (y c) (-2) 2 ∨ (block y c (y c) (-2) 0 ∧ block y c (!(y c)) 1 3)) :
    ∃ x, x ≠ y ∧ smooth x = y := by
  classical
  rcases one with z | ⟨a,b⟩
  · let x := fun i : ℤ ↦ if i = c then !(y i) else y i
    refine ⟨x,?_,?_⟩
    · intro eq; have bad := congrFun eq c; cases e : y c <;> simp [x,e] at bad
    · funext i
      have s0 : y (c+(-2)) = y c := z _ (by norm_num) (by norm_num)
      have s1 : y (c+(-1)) = y c := z _ (by norm_num) (by norm_num)
      have s3 : y (c+(1)) = y c := z _ (by norm_num) (by norm_num)
      have s4 : y (c+(2)) = y c := z _ (by norm_num) (by norm_num)
      by_cases near : c-1 ≤ i ∧ i ≤ c+1
      · obtain ⟨lo,hi⟩ := near
        have casesI : i = c+(-1) ∨ i = c+(0) ∨ i = c+(1) := by omega
        rcases casesI with rfl | rfl | rfl <;> rw [val] <;> simp only [x,vote]
        all_goals ring_nf at *; simp_all
      · have far (k : ℤ) (l : -1 ≤ k) (u : k ≤ 1) : x (i+k) = y (i+k) := by
          simp only [x]; rw [ite_eq_right (by omega)]
        rw [← congrFun fixed i, val, val]; congr 1
        · simpa only [sub_eq_add_neg] using far (-1) (by decide) (by decide)
        · simpa only [add_zero] using far 0 (by decide) (by decide)
        · exact far 1 (by decide) (by decide)
  · let x := fun i : ℤ ↦ if i = c ∨ i = c+1 then !(y i) else y i
    refine ⟨x,?_,?_⟩
    · intro eq; have bad := congrFun eq c; cases e : y c <;> simp [x,e] at bad
    · funext i
      have s0 : y (c+(-2)) = y c := a _ (by norm_num) (by norm_num)
      have s1 : y (c+(-1)) = y c := a _ (by norm_num) (by norm_num)
      have s3 : y (c+(1)) = !(y c) := b _ (by norm_num) (by norm_num)
      have s4 : y (c+(2)) = !(y c) := b _ (by norm_num) (by norm_num)
      have s5 : y (c+(3)) = !(y c) := b _ (by norm_num) (by norm_num)
      by_cases near : c-1 ≤ i ∧ i ≤ c+2
      · obtain ⟨lo,hi⟩ := near
        have casesI : i = c+(-1) ∨ i = c+(0) ∨ i = c+(1) ∨ i = c+(2) := by omega
        rcases casesI with rfl | rfl | rfl | rfl <;> rw [val] <;> simp only [x,vote]
        all_goals ring_nf at *; simp_all
      · have far (k : ℤ) (l : -1 ≤ k) (u : k ≤ 1) : x (i+k) = y (i+k) := by
          simp only [x]; rw [ite_eq_right (by omega)]
        rw [← congrFun fixed i, val, val]; congr 1
        · simpa only [sub_eq_add_neg] using far (-1) (by decide) (by decide)
        · simpa only [add_zero] using far 0 (by decide) (by decide)
        · exact far 1 (by decide) (by decide)

/-- **A one-site or two-site edit witnesses nonunique stable-tape ancestry.**
Suppose a two-sided bit tape is unchanged by synchronous majority. It has a different
one-step preimage exactly when it contains five consecutive equal bits, or three copies
of one bit immediately followed by three copies of its opposite. In these two cases,
respectively, flipping the central site or flipping the two sites straddling the change
gives such a preimage. No periodicity or finiteness of the competitor's disagreement
set is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines finite-word disagreement distance. The
characterization of a competing smooth-tape ancestor is proved here. -/
theorem ambiguity (y : ℤ → Bool) (fixed : smooth y = y) :
    (∃ x, x ≠ y ∧ smooth x = y) ↔ ∃ c : ℤ,
      (∀ k : ℤ, -2 ≤ k → k ≤ 2 → y (c+k) = y c) ∨
      ((∀ k : ℤ, -2 ≤ k → k ≤ 0 → y (c+k) = y c) ∧
       (∀ k : ℤ, 1 ≤ k → k ≤ 3 → y (c+k) = !(y c))) := by
  classical
  constructor
  · rintro ⟨x,ne,same⟩; obtain ⟨c,bad⟩ := Function.ne_iff.mp ne
    rcases neighborhood x y same fixed c bad with z | z | ⟨a,b⟩
    · exact ⟨c,Or.inl z⟩
    · exact ⟨c,Or.inr z⟩
    · refine ⟨c-1,Or.inr ⟨?_,?_⟩⟩
      · intro k lo hi; have h := a (k-1) (by omega) (by omega)
        have h' := a (-1) (by decide) (by decide)
        have e : c-1+k = c+(k-1) := by ring
        rw [e,h]; simpa only [sub_eq_add_neg] using h'.symm
      · intro k lo hi; have h := b (k-1) (by omega) (by omega)
        have h' := a (-1) (by decide) (by decide)
        have e : c-1+k = c+(k-1) := by ring
        rw [e,h,show c-1 = c+(-1) by ring,h',Bool.not_not]
  · rintro ⟨c,h⟩; exact bump y fixed c h

end MathlibExt.Combinatorics.RigidMajorityTapePreimages
