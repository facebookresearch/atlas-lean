/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # One prescribed cell in a fractional assignment completion -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CompletionCellRange

open Finset

/-- **Allocation increments with given margins.** Nonnegative increments $X_{ij}$ fill
row deficits $r_i$ and column deficits $c_j$. For an initial fractional assignment these
are the amounts remaining below the required totals. Rows and columns need not have the
same index type. Zero deficits and a fully saturated initial matrix are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.3, p. 311, asks for a doubly stochastic
majorant of a substochastic matrix. This residual completion notation is defined here. -/
def Fills {I J : Type*} [Fintype I] [Fintype J] (r : I → ℝ) (c : J → ℝ) (X : I → J → ℝ) :=
  (∀ i j, 0 ≤ X i j) ∧ (∀ i, (∑ j, X i j) = r i) ∧ ∀ j, (∑ i, X i j) = c j

private theorem fill {I J : Type*} [Fintype I] [Fintype J] (r : I → ℝ) (c : J → ℝ)
    (nr : ∀ i, 0 ≤ r i) (nc : ∀ j, 0 ≤ c j) (mass : (∑ i, r i) = ∑ j, c j) :
    ∃ X, Fills r c X := by
  by_cases z : (∑ i, r i)=0
  · have zeroR := (sum_eq_zero_iff_of_nonneg (fun i _ => nr i)).1 z
    have zeroC := (sum_eq_zero_iff_of_nonneg (fun j _ => nc j)).1 (mass ▸ z)
    exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun i => by simp [zeroR i (mem_univ _)],
      fun j => by simp [zeroC j (mem_univ _)]⟩
  · refine ⟨fun i j => r i * c j / (∑ k, r k), fun i j => div_nonneg (mul_nonneg (nr i) (nc j))
      (sum_nonneg fun k _ => nr k), ?_, ?_⟩
    · intro i; rw [← sum_div,← mul_sum,← mass, mul_div_cancel_right₀ _ z]
    · intro j; rw [← sum_div,← sum_mul]; field_simp

/-- **Attainable interval for a distinguished cell.** Let finitely many row deficits and finitely
many column deficits be nonnegative, with the same total $M$. A selected row has deficit $R$ and a
selected column deficit $C$. Some completion allocates exactly $t$ at their intersection if and only
if $\max(0,R+C-M)≤t≤\min(R,C)$. Both endpoints and every intermediate amount are attained. This
describes the increment, which must be added to any pre-existing mass in the cell. No other
cell-specific upper bounds are imposed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.3, p. 311, asks for completion without
prescribing a cell. The full prescribed-cell interval is proved here. -/
theorem interval {I J : Type*} [Fintype I] [Fintype J] (r : I → ℝ) (c : J → ℝ) (i : I) (j : J)
    (nr : ∀ k, 0 ≤ r k) (nc : ∀ k, 0 ≤ c k) (mass : (∑ k, r k) = ∑ k, c k) (t : ℝ) :
    (∃ X, Fills r c X ∧ X i j=t) ↔
      t ∈ Set.Icc (max 0 (r i + c j - (∑ k, c k))) (min (r i) (c j)) := by
  classical
  constructor
  · rintro ⟨X,⟨pos, row, col⟩, rfl⟩
    have ce (k) : X i k ≤ c k := col k ▸ single_le_sum (fun a _ => pos a k) (mem_univ i)
    have rr : X i j ≤ r i := row i ▸ single_le_sum (fun b _ => pos i b) (mem_univ j)
    have q := sum_le_sum (s := univ.erase j) fun k _ => ce k
    refine ⟨max_le (pos _ _) ?_, le_min rr (ce j)⟩
    linarith [sum_erase_add univ c (mem_univ j), sum_erase_add univ (X i) (mem_univ j), row i]
  · rintro ⟨low, high⟩; obtain ⟨nt, l⟩ := max_le_iff.mp low; obtain ⟨tr, tc⟩ := le_min_iff.mp high
    let Z := ∑ k ∈ univ.erase j, c k
    have total : Z + c j=∑ k, c k := sum_erase_add _ _ (mem_univ _)
    have nz : 0 ≤ Z := sum_nonneg fun k _ => nc k
    let a := (r i - t) / Z; have az : 0 ≤ a := div_nonneg (sub_nonneg.mpr tr) nz
    have fit : a ≤ 1 ∧ a * Z=r i - t := by
      by_cases zero : Z=0
      · simp [a, zero]; linarith
      · have zpos := lt_of_le_of_ne nz (Ne.symm zero)
        exact ⟨(div_le_one zpos).2 (by linarith), div_mul_cancel₀ _ zero⟩
    let y := fun k => if k=j then t else a * c k
    have box (k) : y k ∈ Set.Icc 0 (c k) := by
      by_cases eq : k=j
      · subst k; simpa [y] using And.intro nt tc
      · simp only [y, ite_eq_right eq, Set.mem_Icc]
        exact ⟨mul_nonneg az (nc k), by linarith [mul_le_mul_of_nonneg_right fit.1 (nc k)]⟩
    have ys : (∑ k, y k) = r i := by
      rw [← sum_erase_add univ y (mem_univ j)]; have h : (∑ k ∈ univ.erase j, y k) = a * Z := by
        dsimp [Z]; rw [mul_sum]; apply sum_congr rfl; intro k mem
        exact ite_eq_right (ne_of_mem_erase mem)
      rw [h, fit.2]; simp [y]
    let R := fun k => if k=i then 0 else r k; let C := fun k => c k - y k
    have rs : (∑ k, R k) = (∑ k, r k) - r i := by
      have eq : (∑ k ∈ univ.erase i, R k) = ∑ k ∈ univ.erase i, r k := by
        apply sum_congr rfl; intro k hk; exact ite_eq_right (ne_of_mem_erase hk)
      rw [← sum_erase_add univ R (mem_univ i), eq]; simp only [R, ite_true, add_zero]
      linarith [sum_erase_add univ r (mem_univ i)]
    obtain ⟨X, pos, row, col⟩ := fill R C (fun k => by dsimp [R]; split_ifs <;> simp [nr])
      (fun k => sub_nonneg.mpr (box k).2) (by dsimp [C]; rw [rs, sum_sub_distrib, ys, mass])
    have zero (k) : X i k=0 := by
      apply le_antisymm _ (pos i k); have h := single_le_sum (fun b _ => pos i b) (mem_univ k)
      rw [row] at h; simpa [R] using h
    let Y := fun k l => X k l + (if k=i then y l else 0)
    refine ⟨Y,⟨fun k l => add_nonneg (pos k l) ?_, ?_, ?_⟩, ?_⟩
    · split_ifs <;> first | exact (box _).1 | exact le_rfl
    · intro k; dsimp [Y]; rw [sum_add_distrib, row]; by_cases eq : k=i <;> simp [R, eq, ys]
    · intro k; dsimp [Y]; rw [sum_add_distrib, col]; simp [C]
    · simp [Y, zero, y]

end MathlibExt.GameTheory.CompletionCellRange
