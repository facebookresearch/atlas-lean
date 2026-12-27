/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Cyclic gluing indices for eight root deletions in E8 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def g : Fin 8 → Fin 8 → ℤ :=
  ![![2, -1, 0, 0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0, 0, 0], ![0, -1, 2, -1, -1, 0, 0, 0],
    ![0, 0, -1, 2, 0, 0, 0, 0], ![0, 0, -1, 0, 2, -1, 0, 0], ![0, 0, 0, 0, -1, 2, -1, 0],
    ![0, 0, 0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, 0, 0, -1, 2]]

private def pair (x y : Fin 8 → ℚ) : ℚ :=
  ∑ j, ∑ k, x j * (g j k : ℚ) * y k

private def ei (i j : Fin 8) : ℚ :=
  if i = j then 1 else 0

private def w : Fin 8 → Fin 8 → ℤ :=
  ![![4, 7, 10, 5, 8, 6, 4, 2], ![7, 14, 20, 10, 16, 12, 8, 4],
    ![10, 20, 30, 15, 24, 18, 12, 6], ![5, 10, 15, 8, 12, 9, 6, 3],
    ![8, 16, 24, 12, 20, 15, 10, 5], ![6, 12, 18, 9, 15, 12, 8, 4],
    ![4, 8, 12, 6, 10, 8, 6, 3], ![2, 4, 6, 3, 5, 4, 3, 2]]

private def d : Fin 8 → ℤ :=
  ![4, 14, 30, 8, 20, 12, 6, 2]

private def frac (i j : Fin 8) : ℚ :=
  ei i j - (w i j : ℚ) / (d i : ℚ)

private def dotG (x : Fin 8 → ℤ) (j : Fin 8) : ℤ :=
  ∑ k, x k * g k j

private theorem dual (i j : Fin 8) : dotG (w i) j = if i = j then 1 else 0 :=
  (by decide +kernel : ∀ i j : Fin 8, dotG (w i) j = if i = j then 1 else 0) i j

private theorem inverse (a b : Fin 8) : ∑ j, g a j * w j b = (if a = b then 1 else 0) :=
  (by decide +kernel : ∀ a b : Fin 8, ∑ j, g a j * w j b = (if a = b then 1 else 0)) a b

private theorem rep (x : Fin 8 → ℤ) (b : Fin 8) : ∑ j, dotG x j * w j b = x b := by
  simp_rw [dotG, Finset.sum_mul]; rw [Finset.sum_comm];
  simp_rw [mul_assoc, ← Finset.mul_sum, inverse]; simp

private theorem testPair (x : Fin 8 → ℤ) (j : Fin 8) :
    pair (fun k ↦ (x k : ℚ)) (ei j) = (dotG x j : ℚ) := by simp [pair, ei, dotG, mul_ite]

private theorem ortho (i : Fin 8) (x : Fin 8 → ℤ) :
    (∀ j : Fin 8, j ≠ i → pair (fun k ↦ (x k : ℚ)) (ei j) = 0) ↔
      ∃ n : ℤ, ∀ k, x k = n * w i k := by
  simp_rw [testPair, Int.cast_eq_zero]; constructor
  · intro h; refine ⟨dotG x i, fun b ↦ ?_⟩; rw [← rep x b]; apply Finset.sum_eq_single i
    · intro j _ hj; rw [h j hj, zero_mul]
    · simp
  · rintro ⟨n, h⟩ j hj; have e : x = fun k ↦ n * w i k := funext h; rw [e, dotG];
    simp_rw [mul_assoc, ← Finset.mul_sum]; change n * dotG (w i) j = 0;
    simp [dual, Ne.symm hj]

private theorem diag (i : Fin 8) : w i i = d i :=
  (by decide +kernel : ∀ i : Fin 8, w i i = d i) i

private theorem quotient (i : Fin 8) (x : Fin 8 → ℤ) :
    (∃ y : Fin 8 → ℤ, y i = 0 ∧ ∃ n : ℤ, ∀ k, x k = y k + n * w i k) ↔ d i ∣ x i := by
  constructor
  · rintro ⟨y, hy, n, h⟩; use n; rw [h i, hy, diag]; ring
  · rintro ⟨n, h⟩; refine ⟨fun k ↦ x k - n * w i k, ?_, n, fun k ↦ by
    simp⟩; dsimp only
    rw [diag, h]; ring

private theorem orderG (i : Fin 8) (n : ℤ) :
    (∀ k : Fin 8, ∃ z : ℤ, (n : ℚ) * frac i k = (z : ℚ)) ↔ d i ∣ n := by
  have hd : (d i : ℚ) ≠ 0 := (by decide +kernel : ∀ i : Fin 8, (d i : ℚ) ≠ 0) i
  have ee (k : Fin 8) : ei i k = ((if i = k then 1 else 0 : ℤ) : ℚ) := by
    split_ifs <;> simp_all [ei]
  constructor
  · intro h; choose z hz using h
    have e (k : Fin 8) : n * w i k = d i * (n * (if i = k then 1 else 0) - z k) := by
      have hk := hz k; rw [frac, ee] at hk; field_simp [hd] at hk;
      exact_mod_cast
        (by linear_combination -hk :
          (n : ℚ) * (w i k : ℚ) =
            (d i : ℚ) * ((n : ℚ) * ((if i = k then 1 else 0 : ℤ) : ℚ) - (z k : ℚ)))
    have one := dual i i; simp only [ite_true, eq_self] at one
    have ex : n = ∑ k, n * w i k * g k i := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      change n = n * dotG (w i) i; rw [one, mul_one]
    rw [ex]; apply Finset.dvd_sum; intro k _; rw [e k, mul_assoc]; exact dvd_mul_right _ _
  · rintro ⟨t, rfl⟩ k; use d i * t * (if i = k then 1 else 0) - t * w i k; rw [frac, ee];
    push_cast; field_simp [hd]

/-- **Cyclic gluing indices for eight root deletions in E8**

In the integral simple-root basis of $E_8$, omit the $i$th root and call the span of the
remaining roots $R_i$. Its integral orthogonal complement has primitive generator $w_i$,
the vector dual to the omitted root. Its squared norm $d_i$ takes the values
$4,14,30,8,20,12,6,2$ in Cohn’s order. A vector belongs to $R_i+\mathbb Zw_i$ exactly when
its $i$th coordinate is divisible by $d_i$. This makes the quotient cyclic of order $d_i$.
The orthogonal projection of the omitted root into the rational span of $R_i$ has squared
norm $2-1/d_i$. It pairs integrally with $R_i$ and has exact order $d_i$ modulo $R_i$.

Source: Henry Cohn, [A conceptual breakthrough in sphere packing](https://arxiv.org/pdf/1611.01685v1#page=8),
arXiv:1611.01685v1 (2016), §3, (3.1) on p. 8 and the dual basis on pp. 9–10. The eight
quotients and projection norms are derived here. -/
public theorem cyclic_gluing_indices_for_eight_root_deletions_in_e8 :
    let g : Fin 8 → Fin 8 → ℤ :=
      ![![2, -1, 0, 0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0, 0, 0], ![0, -1, 2, -1, -1, 0, 0, 0],
        ![0, 0, -1, 2, 0, 0, 0, 0], ![0, 0, -1, 0, 2, -1, 0, 0], ![0, 0, 0, 0, -1, 2, -1, 0],
        ![0, 0, 0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, 0, 0, -1, 2]]
    let pair (x y : Fin 8 → ℚ) : ℚ := ∑ j, ∑ k, x j * (g j k : ℚ) * y k
    let ei (i j : Fin 8) : ℚ := if i = j then 1 else 0
    let w : Fin 8 → Fin 8 → ℤ :=
      ![![4, 7, 10, 5, 8, 6, 4, 2], ![7, 14, 20, 10, 16, 12, 8, 4],
        ![10, 20, 30, 15, 24, 18, 12, 6], ![5, 10, 15, 8, 12, 9, 6, 3],
        ![8, 16, 24, 12, 20, 15, 10, 5], ![6, 12, 18, 9, 15, 12, 8, 4],
        ![4, 8, 12, 6, 10, 8, 6, 3], ![2, 4, 6, 3, 5, 4, 3, 2]]
    let d : Fin 8 → ℤ := ![4, 14, 30, 8, 20, 12, 6, 2]
    let frac (i j : Fin 8) : ℚ := ei i j - (w i j : ℚ) / (d i : ℚ)
    (∀ i : Fin 8,
        (∀ j : Fin 8, pair (fun k ↦ (w i k : ℚ)) (ei j) = ei i j) ∧
          w i i = d i ∧ pair (fun k ↦ (w i k : ℚ)) (fun k ↦ (w i k : ℚ)) = (d i : ℚ)) ∧
      (∀ i : Fin 8,
          ∀ x : Fin 8 → ℤ,
            (∀ j : Fin 8, j ≠ i → pair (fun k ↦ (x k : ℚ)) (ei j) = 0) ↔
              ∃ n : ℤ, ∀ k, x k = n * w i k) ∧
        (∀ i : Fin 8,
            ∀ x : Fin 8 → ℤ,
              (∃ y : Fin 8 → ℤ, y i = 0 ∧ ∃ n : ℤ, ∀ k, x k = y k + n * w i k) ↔ d i ∣ x i) ∧
          ∀ i : Fin 8,
            frac i i = 0 ∧
              pair (frac i) (frac i) = 2 - 1 / (d i : ℚ) ∧
                (∀ j : Fin 8, j ≠ i → pair (frac i) (ei j) = (g i j : ℚ)) ∧
                  ∀ n : ℤ, (∀ k : Fin 8, ∃ z : ℤ, (n : ℚ) * frac i k = (z : ℚ)) ↔ d i ∣ n := by
  intro g pair ei w d frac
  refine ⟨?_, ortho, quotient, ?_⟩
  · exact
      (by decide +kernel :
        ∀ i : Fin 8,
          (∀ j : Fin 8,
              MetaMathlibExt.pair (fun k ↦ (MetaMathlibExt.w i k : ℚ)) (MetaMathlibExt.ei j) =
                MetaMathlibExt.ei i j) ∧
            MetaMathlibExt.w i i = MetaMathlibExt.d i ∧
              MetaMathlibExt.pair (fun k ↦ (MetaMathlibExt.w i k : ℚ))
                  (fun k ↦ (MetaMathlibExt.w i k : ℚ)) =
                (MetaMathlibExt.d i : ℚ))
  · intro i; refine ⟨?_, ?_, ?_, orderG i⟩
    · exact (by decide +kernel : ∀ i : Fin 8, MetaMathlibExt.frac i i = 0) i
    · exact
        (by decide +kernel :
            ∀ i : Fin 8,
              MetaMathlibExt.pair (MetaMathlibExt.frac i) (MetaMathlibExt.frac i) =
                2 - 1 / (MetaMathlibExt.d i : ℚ))
          i
    · exact
        (by decide +kernel :
            ∀ i j : Fin 8,
              j ≠ i →
                MetaMathlibExt.pair (MetaMathlibExt.frac i) (MetaMathlibExt.ei j) =
                  (MetaMathlibExt.g i j : ℚ))
          i

end MetaMathlibExt
