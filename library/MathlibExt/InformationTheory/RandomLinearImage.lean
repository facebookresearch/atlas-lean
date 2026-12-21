/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Hitting a fixed target by a random binary linear map

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.4, Lemma 23.4.4, p. 443.
-/

namespace InformationTheory

open Matrix Finset

private abbrev V (n : ℕ) := Fin n → ZMod 2
private abbrev Mat (d k : ℕ) := Matrix (Fin k) (Fin d) (ZMod 2)

variable {d k : ℕ}

private def evalHom (y : V d) : Mat d k →+ V k where
  toFun A := A *ᵥ y
  map_zero' := zero_mulVec _
  map_add' A B := add_mulVec A B y

private def column (i : Fin d) (z : V k) : Mat d k := of fun r j ↦ if i = j then z r else 0

private lemma column_apply (i : Fin d) (z : V k) (y : V d) (r : Fin k) :
    (column i z *ᵥ y) r = z r * y i := by
  simp [column, mulVec, dotProduct, ite_mul]

private lemma bit_ne_zero {b : ZMod 2} (hb : b ≠ 0) : b = 1 := by
  fin_cases b <;> first | rfl | exact (hb rfl).elim

private lemma eval_surj {y : V d} (hy : y ≠ 0) : Function.Surjective (evalHom (k := k) y) := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
  intro z
  refine ⟨column i z, funext fun r ↦ ?_⟩
  change (column i z *ᵥ y) r = _
  simp [column_apply, bit_ne_zero hi]

private lemma adjustable {u v : V d} {j : Fin d} (hu : u j = 1) (hv : v j = 0) (hv' : v ≠ 0)
    (a b : V k) : ∃ A : Mat d k, A *ᵥ u = a ∧ A *ᵥ v = b := by
  obtain ⟨B, hB⟩ := eval_surj hv' b
  change B *ᵥ v = b at hB
  refine ⟨B + column j (a - B *ᵥ u), ?_, ?_⟩ <;>
    ext r <;> simp [add_mulVec, column_apply, hu, hv, hB]

private lemma eval_pair_surj {u v : V d} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Function.Surjective ((evalHom (k := k) u).prod (evalHom v)) := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ v j := Function.ne_iff.mp huv
  rintro ⟨a, b⟩
  by_cases hz : v j = 0
  · obtain ⟨A, ha, hb⟩ := adjustable (bit_ne_zero (hz ▸ hj)) hz hv a b
    exact ⟨A, Prod.ext ha hb⟩
  · have hvj := bit_ne_zero hz
    have huj : u j = 0 := by by_contra hn; exact hj ((bit_ne_zero hn).trans hvj.symm)
    obtain ⟨A, hb, ha⟩ := adjustable hvj huj hu b a
    exact ⟨A, Prod.ext ha hb⟩

-- Each fiber of an onto additive homomorphism has the same size.
private lemma card_mul_fiber {G H : Type*} [AddGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (z : H) :
    Fintype.card H * #{g | f g = z} = Fintype.card G := by
  have h (b : H) : #{g | f g = b} = #{g | f g = z} :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf z)
  simpa only [h, sum_const, card_univ, Nat.nsmul_eq_mul] using
    (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ ↦ mem_univ _)).symm

/-- **A random binary linear map hits a prescribed target.** Let $S$ be a subset of
$\mathbb F_2^d$ of size at least $N ≥ 1$. For every $z ∈ \mathbb F_2^k$, a uniformly chosen
$k$-by-$d$ binary matrix maps at least one element of $S$ to $z$ with probability at least
$1-2^k/N$. The probability is the number of successful matrices divided by the number of all
matrices; no independence or nonzero restriction is imposed on $S$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.4, Lemma 23.4.4, p. 443. -/
public theorem uniform_binary_matrix_hit_probability_ge {d k N : ℕ}
    (S : Finset (Fin d → ZMod 2)) (hN : 1 ≤ N) (hS : N ≤ S.card) (z : Fin k → ZMod 2) :
    1 - (2 : ℝ) ^ k / N ≤
      (#{A : Matrix (Fin k) (Fin d) (ZMod 2) | ∃ y ∈ S, A *ᵥ y = z} : ℝ) /
        Fintype.card (Matrix (Fin k) (Fin d) (ZMod 2)) := by
  classical
  let T := S.erase 0
  let s : ℝ := T.card
  let Q : ℝ := Fintype.card (V k)
  let M : ℝ := Fintype.card (Mat d k)
  let I (y : V d) (A : Mat d k) : ℝ := if A *ᵥ y = z then 1 else 0
  let D (y : V d) (A : Mat d k) := Q * I y A - 1
  let hit (A : Mat d k) := ∃ y ∈ S, A *ᵥ y = z
  let miss : ℝ := #{A | ¬hit A}
  have hQ : Q = (2 : ℝ) ^ k := by simp [Q, V, ZMod.card]
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have h1 {y : V d} (hy : y ∈ T) : Q * ∑ A, I y A = M := by
    simp only [I, Q, M, sum_boole]
    exact_mod_cast card_mul_fiber (evalHom y) (eval_surj (mem_erase.mp hy).1) z
  have h2 {u v : V d} (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) :
      Q ^ 2 * ∑ A, I u A * I v A = M := by
    let f := (evalHom (k := k) u).prod (evalHom v)
    have h (A : Mat d k) : I u A * I v A = if f A = (z, z) then (1 : ℝ) else 0 := by
      change (if _ then _ else _) * (if _ then _ else _) =
        if (A *ᵥ u, A *ᵥ v) = (z, z) then _ else _
      split_ifs <;> simp_all
    simp only [h, Q, M, sum_boole]
    have hf := card_mul_fiber f (eval_pair_surj (mem_erase.mp hu).1 (mem_erase.mp hv).1 hne) (z, z)
    simp only [Fintype.card_prod, ← sq] at hf
    exact_mod_cast hf
  have hcross {u v : V d} (hu : u ∈ T) (hv : v ∈ T) :
      ∑ A, D u A * D v A = if u = v then M * (Q - 1) else 0 := by
    have expand : ∑ A, D u A * D v A = Q ^ 2 * ∑ A, I u A * I v A -
        Q * ∑ A, I u A - Q * ∑ A, I v A + M := by
      simp only [mul_sum, ← sum_sub_distrib, show M = ∑ _ : Mat d k, (1 : ℝ) by simp [M],
        ← sum_add_distrib]
      exact sum_congr rfl fun A _ ↦ by dsimp [D]; ring
    rw [expand, h1 hu, h1 hv]
    rcases eq_or_ne u v with rfl | hne
    · have hidem (A : Mat d k) : I u A * I u A = I u A := by dsimp [I]; split <;> norm_num
      simp only [hidem, ite_true]
      nlinarith only [congrArg (Q * ·) (h1 hu)]
    · rw [h2 hu hv hne, ite_eq_right hne]; ring
  have hvar : ∑ A, (∑ y ∈ T, D y A) ^ 2 = s * (M * (Q - 1)) := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ u ∈ T, ∑ v ∈ T, if u = v then M * (Q - 1) else 0 := by
        refine sum_congr rfl fun u hu ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun v hv ↦ hcross hu hv
      _ = _ := by simp [s, nsmul_eq_mul]
  have hcheb : miss * s ^ 2 ≤ s * (M * (Q - 1)) := by
    rw [← hvar]
    calc
      _ = ∑ A : Mat d k, if ¬hit A then s ^ 2 else 0 := by simp [miss, sum_ite, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun A _ ↦ by
        by_cases h : hit A
        · simpa only [h, not_true_eq_false, ite_false] using sq_nonneg (∑ y ∈ T, D y A)
        · simp only [h, not_false_eq_true, ite_true]
          have hD (y) (hy : y ∈ T) : D y A = -1 := by
            simp [D, I, show A *ᵥ y ≠ z from fun he ↦ h ⟨y, (mem_erase.mp hy).2, he⟩]
          rw [sum_congr rfl hD]; simp [s, nsmul_eq_mul]
  have htot : (#{A | hit A} : ℝ) + miss = M := by
    dsimp only [miss, M]
    exact_mod_cast (card_filter_add_card_filter_not (s := univ) hit).trans card_univ
  have hcount : (N : ℝ) ≤ s + 1 := by
    have ht : S.card ≤ T.card + 1 := by
      by_cases hz : 0 ∈ S
      · exact (card_erase_add_one hz).ge
      · simp [T, erase_eq_of_notMem hz]
    dsimp only [s]
    exact_mod_cast hS.trans ht
  have hm : 0 ≤ miss := Nat.cast_nonneg _
  have hmM : miss ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) (#{A | hit A})]
  have hmiss : miss * N ≤ M * Q := by
    by_cases hs : s = 0
    · rw [hs, zero_add] at hcount
      have hQ₁ : 1 ≤ Q := Nat.one_le_cast.mpr Fintype.card_pos
      exact (mul_le_of_le_one_right hm hcount).trans (hmM.trans (le_mul_of_one_le_right hM.le hQ₁))
    · have hs' : 0 < s := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hs)
      have hc : miss * s ≤ M * (Q - 1) := by
        apply (mul_le_mul_iff_left₀ hs').mp
        linarith only [hcheb]
      nlinarith only [mul_le_mul_of_nonneg_left hcount hm, hc, hmM]
  change 1 - (2 : ℝ) ^ k / N ≤ (#{A | hit A} : ℝ) / M
  rw [← hQ, le_div_iff₀ hM, sub_mul, one_mul, sub_le_iff_le_add]
  have hd : Q / N * M = (M * Q) / N := by ring
  rw [hd]
  linarith only [htot, (le_div_iff₀ hN').mpr hmiss]

end InformationTheory
