/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PartiallySedentaryRangeShift

/-! # Tests for the critical climate speed of partially sedentary populations -/

open Set
open Domains.Biology.Ecology.PartiallySedentaryRangeShift

namespace DomainsTest.Biology.Ecology.PartiallySedentaryRangeShift

/-- The top-hat kernel with $\beta = 2$ is $1/8$ at $0$ and $0$ at $5$. -/
example : topHat 2 0 = 1 / 8 ∧ topHat 2 5 = 0 := by
  constructor <;> norm_num [topHat, abs_of_pos]

/-- For $L = 1$ and $c = 2/5$, the point $0$ leaves the patch after $2$ years. -/
example : stepIndex 1 (2 / 5) 0 = 2 :=
  ((stepIndex_steps (by norm_num) (by norm_num)).1 0 (by norm_num) 2 (by norm_num)).2
    (by norm_num)

/-- For $L = 1$ and $c = 2/5$, the step index takes the values $1$, $2$, $3$ on the patch. -/
example : stepIndex 1 (2 / 5) '' Icc (-(1 / 2)) (1 / 2) = Icc 1 3 := by
  rw [(stepIndex_steps (by norm_num) (by norm_num)).2]
  congr 1
  rw [show ⌊(1 : ℝ) / (2 / 5)⌋₊ = 2 from (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)]

/-- When $L/c = 2$, only the left endpoint takes three years to leave. There are just two
positive-length steps. -/
example : {x ∈ Icc (-1 : ℝ) 1 | stepIndex 2 1 x = 3} = {-1} ∧
    {j : ℕ | 0 < MeasureTheory.volume {x ∈ Icc (-1 : ℝ) 1 | stepIndex 2 1 x = j}}.ncard = 2 := by
  have hl := (stepIndex_last_step (L := 2) (c := 1) (by norm_num) (by norm_num)).2
  have hp := (stepIndex_positive_steps (L := 2) (c := 1) (by norm_num) (by norm_num)).2
  norm_num at hl hp
  exact ⟨hl, hp⟩

/-- When $L/c = 5/2$, the third step has positive length and includes both endpoints. -/
example : {x ∈ Icc (-(5 / 2 : ℝ)) (5 / 2) | stepIndex 5 2 x = 3} = Icc (-(5 / 2)) (-(3 / 2)) ∧
    {j : ℕ | 0 < MeasureTheory.volume {x ∈ Icc (-(5 / 2 : ℝ)) (5 / 2) | stepIndex 5 2 x = j}} =
      Set.Icc 1 3 := by
  have hl := (stepIndex_last_step (L := 5) (c := 2) (by norm_num) (by norm_num)).1
  have hp := (stepIndex_positive_steps (L := 5) (c := 2) (by norm_num) (by norm_num)).1
  have hf : ⌊(5 : ℝ) / 2⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  have hc : ⌈(5 : ℝ) / 2⌉₊ = 3 := (Nat.ceil_eq_iff (by norm_num)).2 (by norm_num)
  norm_num [hf, hc] at hl hp ⊢
  exact ⟨hl, hp⟩

/-- The indicator of the patch $[-1/2, 1/2]$. -/
noncomputable def patchIndicator (x : ℝ) : ℝ :=
  if x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) then 1 else 0

/-- For $L = 1$, $c = 2$, $\beta = 2$, $p = 1$ and $R = 8$, the indicator of the patch is an
eigenfunction for the eigenvalue $1$. -/
theorem isEigenpair_patchIndicator : IsEigenpair 1 2 1 8 (topHat 2) 1 patchIndicator := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  swap
  · have hx' : x ∉ Icc (-(1 / 2 : ℝ)) (1 / 2) := by simpa using hx
    rw [patchIndicator]
    exact ite_eq_right_iff.2 fun h => absurd h hx'
  have hx' : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by simpa using hx
  have h : ∫ y in (-((1 : ℝ) / 2))..(1 / 2), 1 * 8 * patchIndicator y * topHat 2 (x - y + 2) =
      ∫ _ in (-((1 : ℝ) / 2))..(1 / 2), (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by norm_num)] at hy
    have hk : |x - y + 2| ≤ 2 * 2 := by
      rw [abs_le]
      constructor <;> linarith [hx'.1, hx'.2, hy.1, hy.2]
    simp only [patchIndicator, hy, topHat, hk, ite_true]
    norm_num
  rw [h, intervalIntegral.integral_const, smul_eq_mul]
  simp only [patchIndicator, hx', ite_true]
  norm_num

/-- For this eigenfunction, the critical-speed equation (with $q = 0$, $N = 0$ and
$\epsilon = 1/2$) returns the climate speed $c = 2$. -/
example : (2 : ℝ) = 4 * 2 * (1 - 0) /
    (1 * 8 * (((0 : ℕ) : ℝ) + 1 / 2 * (1 - 0 ^ (0 + 1)) - 0 * (1 - 0 ^ 0) / (1 - 0))) := by
  have hne : patchIndicator ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [patchIndicator] at this
  have hceil : ⌈(1 : ℝ) / 2⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have := (criticalSpeed_eq (L := 1) (c := 2) (β := 2) (p := 1) (R := 8) (q := 0) (ε := 1 / 2)
    (N := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hceil])
    (by norm_num) isEigenpair_patchIndicator hne).2.2.1 (by norm_num)
  exact this

/-- For $L = 1$, $\beta = 4/5$, $p = 1/2$ and $R = 3$ (so $q = 3/2$), a nonzero eigenfunction for
the eigenvalue $1$ at a speed $c \in [1/3, 1/2)$ forces $c = 157/360$. -/
example {c : ℝ} {u : ℝ → ℝ} (hc1 : 1 / 3 ≤ c) (hc2 : c < 1 / 2)
    (hu : IsEigenpair 1 c (1 / 2) 3 (topHat (4 / 5)) 1 u) (hu0 : u ≠ 0) : c = 157 / 360 := by
  have hc : 0 < c := by linarith
  have hceil : ⌈1 / c⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num, lt_div_iff₀ hc]
      linarith
    · rw [div_le_iff₀ hc]
      push_cast
      linarith
  have h := (criticalSpeed_eq (L := 1) (c := c) (β := 4 / 5) (p := 1 / 2) (R := 3)
    (q := 3 / 2) (ε := 1 / c - 2) (N := 2) (by norm_num) hc (by linarith) (by norm_num)
    (by rw [hceil]) (by norm_num) hu hu0).2.2.1 (by norm_num)
  have hD : (1 : ℝ) / 2 * 3 * ((2 : ℕ) + (1 / c - 2) * (1 - (3 / 2) ^ (2 + 1)) -
      3 / 2 * (1 - (3 / 2) ^ 2) / (1 - 3 / 2)) = 9 / 2 - 57 / (16 * c) := by
    field_simp
    ring
  rw [hD, eq_div_iff (by
    intro h0
    have : 9 / 2 * c = 57 / 16 := by
      field_simp at h0
      linarith
    linarith)] at h
  field_simp at h
  linarith

/-- For $L = 1$, $\beta = 3/4$, $p = 1/2$ and $R = 2$ (so $q = 1$), a nonzero eigenfunction for the
eigenvalue $1$ at a speed $c \in [1/5, 1/4)$ forces $c = 1/5$, where $L/c = 5$ is an integer. -/
example {c : ℝ} {u : ℝ → ℝ} (hc1 : 1 / 5 ≤ c) (hc2 : c < 1 / 4)
    (hu : IsEigenpair 1 c (1 / 2) 2 (topHat (3 / 4)) 1 u) (hu0 : u ≠ 0) : c = 1 / 5 := by
  have hc : 0 < c := by linarith
  have hceil : ⌈1 / c⌉₊ = 5 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [show ((5 - 1 : ℕ) : ℝ) = 4 by norm_num, lt_div_iff₀ hc]
      linarith
    · rw [div_le_iff₀ hc]
      push_cast
      linarith
  have h := (criticalSpeed_eq (L := 1) (c := c) (β := 3 / 4) (p := 1 / 2) (R := 2)
    (q := 1) (ε := 1 / c - 4) (N := 4) (by norm_num) hc (by linarith) (by norm_num)
    (by rw [hceil]) (by norm_num) hu hu0).2.2.2 rfl
  have hD : (1 : ℝ) / 2 * 2 * ((4 : ℕ) + 1) * ((4 : ℕ) / 2 + (1 / c - 4)) = 5 / c - 10 := by
    field_simp
    ring
  rw [hD, eq_div_iff (by
    intro h0
    have : c = 1 / 2 := by
      field_simp at h0
      linarith
    linarith)] at h
  field_simp at h
  linarith

end DomainsTest.Biology.Ecology.PartiallySedentaryRangeShift
