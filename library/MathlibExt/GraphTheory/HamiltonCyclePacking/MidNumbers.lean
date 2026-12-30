/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.MidSetup

import MathlibExt.GraphTheory.HamiltonCyclePacking.DenseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The numbers for a mean degree between the logarithm and one of its powers
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- The constants of the construction. -/
structure MidConsts (δ C₁ m₀ ε₁ c₀ ν γ₀ K₀ : ℝ) : Prop where
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 100
  C0 : 0 < C₁
  m0 : 0 < m₀
  m1 : m₀ ≤ 1
  ε0 : ε₁ = δ / 10 ^ 5
  c0 : c₀ = m₀ / 400
  ν0 : ν = ε₁ * c₀ / 100
  γ0 : γ₀ = m₀ / 10 ^ 6
  K1 : 10 ^ 7 / (ε₁ ^ 2 * c₀) ≤ √K₀
  K2 : 10 ^ 4 / γ₀ ≤ √K₀
  K3 : 10 ^ 3 * (1 / (c₀ * ν ^ 2)) ≤ √K₀
  K4 : 1 ≤ K₀

/-- Given `0 < δ ≤ 1 / 100`, `C₁ > 0` and `0 < m₀ ≤ 1`, there are parameters satisfying
`MidConsts`. -/
theorem exists_midConsts {δ C₁ m₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hC : 0 < C₁) (hm : 0 < m₀)
    (hm1 : m₀ ≤ 1) : ∃ ε₁ c₀ ν γ₀ K₀ : ℝ, MidConsts δ C₁ m₀ ε₁ c₀ ν γ₀ K₀ := by
  obtain ⟨ε₁, h1⟩ : ∃ x, x = δ / 10 ^ 5 := ⟨_, rfl⟩
  obtain ⟨c₀, h2⟩ : ∃ x, x = m₀ / 400 := ⟨_, rfl⟩
  obtain ⟨ν, h3⟩ : ∃ x, x = ε₁ * c₀ / 100 := ⟨_, rfl⟩
  obtain ⟨γ₀, h4⟩ : ∃ x, x = m₀ / 10 ^ 6 := ⟨_, rfl⟩
  have p1 : 0 < ε₁ := by rw [h1]; positivity
  have p2 : 0 < c₀ := by rw [h2]; positivity
  have p3 : 0 < ν := by rw [h3]; positivity
  have p4 : 0 < γ₀ := by rw [h4]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = 10 ^ 7 / (ε₁ ^ 2 * c₀) + 10 ^ 4 / γ₀
    + 10 ^ 3 * (1 / (c₀ * ν ^ 2)) + 1 :=
    ⟨_, rfl⟩
  have q1 : 0 < 10 ^ 7 / (ε₁ ^ 2 * c₀) := by positivity
  have q2 : 0 < 10 ^ 4 / γ₀ := by positivity
  have q3 : 0 < 10 ^ 3 * (1 / (c₀ * ν ^ 2)) := by positivity
  have hS1 : 1 ≤ S := by linarith
  refine ⟨ε₁, c₀, ν, γ₀, S ^ 2, hδ, hδ1, hC, hm, hm1,
    h1, h2, h3, h4, ?_, ?_, ?_, one_le_pow₀ hS1⟩ <;>
    rw [Real.sqrt_sq (by linarith)] <;> linarith

private theorem sq_le_two_pow (x : ℕ) : (x : ℝ) ^ 2 ≤ 9 / 8 * 2 ^ x := by
  rcases Nat.lt_or_ge x 4 with h | h
  · interval_cases x <;> norm_num
  · have h1 : x ^ 2 ≤ 2 ^ x := by
      induction x, h using Nat.le_induction with
      | base => norm_num
      | succ x hx ih => rw [pow_succ 2 x]; nlinarith
    have h2 : (x : ℝ) ^ 2 ≤ 2 ^ x := by exact_mod_cast h1
    have : (0 : ℝ) < 2 ^ x := by positivity
    linarith

/-- The facts about the size of the mean degree `d = p n`, with `l = log n` and `Y = √(d l)`. -/
structure MidFacts (l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ : ℝ) (m : ℕ) : Prop where
  l0 : 1000 ≤ l
  Y0 : 0 < Y
  Y2 : Y ^ 2 = d * l
  Yd : 10 ^ 4 / γ₀ * Y ≤ d
  Yl : 10 ^ 7 / (ε₁ ^ 2 * c₀) * l ≤ Y
  m0 : 0 < m
  g1 : c₀ * Y / 2 ≤ d / 2 ^ (m + 1)
  g2 : d / 2 ^ (m + 1) ≤ c₀ * Y
  m1 : (m : ℝ) + 1 ≤ 60 * Real.log l
  m2 : 6 * l * (m + 1) ≤ ν * Y
  m3 : 1000 * ((m : ℝ) + 1) ≤ ν * Y
  w1 : 100 * ((m + 1) * (C₁ * √d)) ≤ d
  w2 : 6 * ((m + 1) * (C₁ * √d)) * (m + 1) ≤ ν * Y

/-- For any fixed real `A` and natural `k`, eventually `A (log l) ^ k ≤ √l`. -/
theorem eventually_loglog (A : ℝ) (k : ℕ) :
    ∀ᶠ l : ℝ in Filter.atTop, A * (Real.log l) ^ k ≤ √l := by
  have h3 := (eventually_pow_le_exp A k (show (0 : ℝ) < 1 / 2 by norm_num))
  have h4 := Real.tendsto_log_atTop.eventually h3
  filter_upwards [h4, Filter.eventually_gt_atTop 0] with l h5 h6
  refine h5.trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h6]; ring_nf

private theorem mid_logs {c₀ ν C₁ : ℝ} (p2 : 0 < c₀) (p3 : 0 < ν) :
    ∀ᶠ l : ℝ in Filter.atTop, Real.log (2 / c₀) ≤ Real.log l ∧
      7200 * 6 * C₁ * (Real.log l) ^ 2 ≤ ν * √l ∧ 6000 * C₁ * Real.log l ≤ √l := by
  filter_upwards [Filter.eventually_ge_atTop (2 / c₀), eventually_loglog (7200 * 6 * C₁ / ν) 2,
    eventually_loglog (6000 * C₁) 1] with l l1 l2 l3
  refine ⟨Real.log_le_log (by positivity) l1, ?_, by rwa [pow_one] at l3⟩
  calc 7200 * 6 * C₁ * Real.log l ^ 2 = ν * (7200 * 6 * C₁ / ν * Real.log l ^ 2) := by field_simp
    _ ≤ _ := by gcongr

/- The number of halvings is of the order of the double logarithm. -/
private theorem mid_halvings {l z c₀ ν : ℝ} {m : ℕ} (hl : 1000 ≤ l) (hz0 : 0 < z) (p2 : 0 < c₀)
    (p3 : 0 < ν)
    (hzl : z ≤ l ^ 35) (l1 : Real.log (2 / c₀) ≤ Real.log l)
    (hz1 : 10 ^ 3 * (1 / (c₀ * ν ^ 2)) ≤ z) (m3 : (2 : ℝ) ^ (m + 1) ≤ 2 / c₀ * z) :
    (m : ℝ) + 1 ≤ 60 * Real.log l ∧ 6 * ((m : ℝ) + 1) ≤ ν * z := by
  have hlogl : 0 < Real.log l := Real.log_pos (by linarith)
  constructor
  · have e1 : (2 : ℝ) ^ (m + 1) ≤ 2 / c₀ * l ^ 35 := m3.trans (by gcongr)
    have e2 := Real.log_le_log (by positivity) e1
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at e2
    push_cast at e2
    have e3 := Real.log_two_gt_d9
    have e4 : ((m : ℝ) + 1) * 0.69 ≤ (m + 1) * Real.log 2 := by gcongr; linarith
    linarith
  · have hsq := sq_le_two_pow (m + 1)
    have hm2 : ((m : ℝ) + 1) ^ 2 ≤ 9 / 4 * (z / c₀) := by
      have e1 : (((m + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 / 8 * (2 / c₀ * z) := hsq.trans (by gcongr)
      push_cast at e1
      refine e1.trans (le_of_eq ?_); ring
    have hmz : (6 * ((m : ℝ) + 1)) ^ 2 ≤ (ν * z) ^ 2 := by
      have e2 : 81 * (z / c₀) ≤ ν ^ 2 * z ^ 2 := by
        have e3 : 81 / c₀ ≤ ν ^ 2 * z := by
          calc 81 / c₀ ≤ ν ^ 2 * (10 ^ 3 * (1 / (c₀ * ν ^ 2))) := by
                rw [div_le_iff₀ p2]; field_simp; norm_num
            _ ≤ _ := by gcongr
        calc 81 * (z / c₀) = 81 / c₀ * z := by ring
          _ ≤ ν ^ 2 * z * z := by gcongr
          _ = _ := by ring
      rw [mul_pow, mul_pow]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hmz

/- The conditions for the closing pairs. -/
private theorem mid_closing {l d Y C₁ ν : ℝ} {m : ℕ} (hl : 1000 ≤ l) (hld : l ≤ d)
    (hC : 0 < C₁)
    (hY : Y = √(d * l)) (hm1 : (m : ℝ) + 1 ≤ 60 * Real.log l)
    (l2 : 7200 * 6 * C₁ * (Real.log l) ^ 2 ≤ ν * √l) (l3 : 6000 * C₁ * Real.log l ≤ √l) :
    100 * ((m + 1) * (C₁ * √d)) ≤ d ∧ 6 * ((m + 1) * (C₁ * √d)) * (m + 1) ≤ ν * Y := by
  have hl' : 0 < l := by linarith
  have hd0 : 0 < d := by linarith
  have hlogl : 0 < Real.log l := Real.log_pos (by linarith)
  have hsd : √d * √d = d := Real.mul_self_sqrt hd0.le
  have hsdl : √d * √l = Y := by rw [hY, Real.sqrt_mul hd0.le]
  have hsl0 : 0 < √l := by positivity
  have hsd0 : 0 < √d := by positivity
  have hld : √l ≤ √d := Real.sqrt_le_sqrt hld
  constructor
  · calc 100 * (((m : ℝ) + 1) * (C₁ * √d)) ≤ 100 * (60 * Real.log l * (C₁ * √d)) := by gcongr
      _ = 6000 * C₁ * Real.log l * √d := by ring
      _ ≤ √l * √d := by gcongr
      _ ≤ √d * √d := by gcongr
      _ = d := hsd
  · calc 6 * (((m : ℝ) + 1) * (C₁ * √d)) * (m + 1) = 6 * C₁ * (m + 1) ^ 2 * √d := by ring
      _ ≤ 6 * C₁ * (60 * Real.log l) ^ 2 * √d := by gcongr
      _ = 21600 * C₁ * Real.log l ^ 2 * √d := by ring
      _ ≤ 7200 * 6 * C₁ * Real.log l ^ 2 * √d := by gcongr; norm_num
      _ ≤ ν * √l * √d := by gcongr
      _ = ν * Y := by rw [← hsdl]; ring

/-- Under `MidConsts`, for large `l` and every `K₀ l ≤ d ≤ l ^ 70` there is a stage count
satisfying `MidFacts` at scale `√(d l)`. -/
theorem exists_midFacts {δ C₁ m₀ ε₁ c₀ ν γ₀ K₀ : ℝ} (h : MidConsts δ C₁ m₀ ε₁ c₀ ν γ₀ K₀) :
    ∀ᶠ l : ℝ in Filter.atTop, ∀ d : ℝ, K₀ * l ≤ d → d ≤ l ^ 70 →
      ∃ m : ℕ, MidFacts l d (√(d * l)) δ C₁ m₀ ε₁ c₀ ν γ₀ m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have p1 : 0 < ε₁ := by rw [h6]; positivity
  have p2 : 0 < c₀ := by rw [h7]; positivity
  have p3 : 0 < ν := by rw [h8]; positivity
  have p4 : 0 < γ₀ := by rw [h9]; positivity
  have hc1 : c₀ ≤ 1 / 400 := by rw [h7]; linarith
  filter_upwards [mid_logs (C₁ := C₁) p2 p3, Filter.eventually_ge_atTop 1000]
    with l hl hl0 d hd1 hd2
  obtain ⟨l1, l2, l3⟩ := hl
  have hl' : 0 < l := by linarith
  have hld : l ≤ d := le_trans (le_mul_of_one_le_left hl'.le h13) hd1
  have hd0 : 0 < d := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = √(d / l) := ⟨_, rfl⟩
  have hz1 : √K₀ ≤ z := by
    rw [hz]; refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hl']; exact hd1
  have hK1 : 1 ≤ √K₀ := Real.one_le_sqrt.mpr h13
  have hz0 : 0 < z := by linarith
  have hz2 : z ^ 2 = d / l := by rw [hz]; exact Real.sq_sqrt (by positivity)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = √(d * l) := ⟨_, rfl⟩
  rw [← hY]
  have hYz : Y = l * z := by
    have e1 : d * l = (l * z) ^ 2 := by rw [mul_pow, hz2]; field_simp
    rw [hY, e1, Real.sqrt_sq (by positivity)]
  have hY0 : 0 < Y := by rw [hYz]; positivity
  have hY2 : Y ^ 2 = d * l := by rw [hY]; exact Real.sq_sqrt (by positivity)
  have hdz : d = z * Y := by
    have e1 : z ^ 2 * l = d := by rw [hz2]; field_simp
    rw [hYz, ← e1]; ring
  have hzg : 2 * (c₀ * Y) ≤ d := by
    have : 2 * c₀ ≤ z := by linarith
    calc 2 * (c₀ * Y) = 2 * c₀ * Y := by ring
      _ ≤ z * Y := by gcongr
      _ = d := hdz.symm
  obtain ⟨m, m0, m1, m2, m3⟩ := exists_halving (D := d) (g := c₀ * Y) (by positivity) hzg
  have m3' : (2 : ℝ) ^ (m + 1) ≤ 2 / c₀ * z := by
    refine m3.trans (le_of_eq ?_)
    rw [hdz]; field_simp
  have hzl : z ≤ l ^ 35 := by
    rw [hz, Real.sqrt_le_left (by positivity), div_le_iff₀ hl']
    calc d ≤ l ^ 70 := hd2
      _ ≤ l ^ 70 * l := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = (l ^ 35) ^ 2 * l := by ring
  obtain ⟨hm1, hmz'⟩ := mid_halvings hl0 hz0 p2 p3 hzl l1 (h12.trans hz1) m3'
  obtain ⟨w1, w2⟩ := mid_closing hl0 hld h3 hY hm1 l2 l3
  refine ⟨m, hl0, hY0, hY2, ?_, ?_, m0, m1, m2, hm1, ?_, ?_, w1, w2⟩
  · rw [hdz]; gcongr; exact h11.trans hz1
  · rw [hYz, mul_comm l z]; gcongr; exact h10.trans hz1
  · rw [hYz]
    calc 6 * l * ((m : ℝ) + 1) = l * (6 * (m + 1)) := by ring
      _ ≤ l * (ν * z) := by gcongr
      _ = _ := by ring
  · rw [hYz]
    calc 1000 * ((m : ℝ) + 1) ≤ l * (6 * (m + 1)) := by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith
      _ ≤ l * (ν * z) := by gcongr
      _ = _ := by ring

/-- The degrees of the pieces. -/
private structure PieceDegrees (P Y l c₀ ε₁ ν : ℝ) (m : ℕ) (x : ℕ → ℝ) (c : ℕ → ℕ) : Prop where
  xe : ∀ j, x j = P / 2 ^ (j + 2)
  lo : ∀ j, j + 1 ≤ m → c₀ * Y / 4 ≤ x j
  lo' : c₀ * Y / 4 ≤ P / 2 ^ (m + 1)
  hi : ∀ j, x j ≤ P / 4
  c1 : ∀ j, |2 * (c j : ℝ) - (1 - 4 * ε₁) * x j| ≤ 2
  c2 : ∀ j, 2 * (c j : ℝ) ≤ x j
  c3 : ∀ j, j + 1 ≤ m → 9 / 20 * x j ≤ c j
  e1 : 25 * (ν * Y) = ε₁ * (c₀ * Y / 4)
  e2 : 10 ^ 6 * l ≤ ε₁ * (c₀ * Y / 4)
  e3 : 1000 * l ≤ c₀ * Y / 4

private theorem exists_pieceDegrees {l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ K₀ P : ℝ} {m : ℕ}
    (h : MidConsts δ C₁ m₀ ε₁ c₀ ν γ₀ K₀) (F : MidFacts l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ m)
    (hP1 : 49 / 50 * d ≤ P) : ∃ (x : ℕ → ℝ) (c : ℕ → ℕ), PieceDegrees P Y l c₀ ε₁ ν m x c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := F
  have p1 : 0 < ε₁ := by rw [h6]; positivity
  have p2 : 0 < c₀ := by rw [h7]; positivity
  have hε1 : ε₁ ≤ 1 / 10 ^ 7 := by rw [h6]; linarith
  have hd0 : 0 < d := by
    have : 0 < d / 2 ^ (m + 1) := lt_of_lt_of_le (by positivity) f7
    by_contra hno
    push Not at hno
    have : d / 2 ^ (m + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hno (by positivity)
    linarith
  have hP0 : 0 < P := by linarith
  have hlo : ∀ i, i ≤ m + 1 → c₀ * Y / 4 ≤ P / 2 ^ i := by
    intro i hi
    calc c₀ * Y / 4 ≤ 49 / 50 * (c₀ * Y / 2) := by
          have : 0 < c₀ * Y := by positivity
          linarith
      _ ≤ 49 / 50 * (d / 2 ^ (m + 1)) := by gcongr
      _ = 49 / 50 * d / 2 ^ (m + 1) := by ring
      _ ≤ P / 2 ^ (m + 1) := by gcongr
      _ ≤ P / 2 ^ i := by gcongr; norm_num
  have e2 : 10 ^ 6 * l ≤ ε₁ * (c₀ * Y / 4) := by
    have e4 : ε₁ * (c₀ * (10 ^ 7 / (ε₁ ^ 2 * c₀) * l) / 4) ≤ ε₁ * (c₀ * Y / 4) := by gcongr
    refine le_trans ?_ e4
    have e5 : ε₁ * (c₀ * (10 ^ 7 / (ε₁ ^ 2 * c₀) * l) / 4) = 10 ^ 7 / 4 * l / ε₁ := by field_simp
    rw [e5, le_div_iff₀ p1]
    have : 10 ^ 6 * l * ε₁ ≤ 10 ^ 6 * l * 1 := by gcongr; linarith
    linarith
  have e3 : 1000 * l ≤ c₀ * Y / 4 := by
    have : ε₁ * (c₀ * Y / 4) ≤ 1 * (c₀ * Y / 4) := by gcongr; linarith
    linarith
  let x : ℕ → ℝ := fun j => P / 2 ^ (j + 2)
  have hx0 : ∀ j, 0 ≤ (1 - 4 * ε₁) * x j / 2 := fun j => by
    have : 0 ≤ x j := by simp only [x]; positivity
    have h' : 0 ≤ 1 - 4 * ε₁ := by linarith
    positivity
  let c : ℕ → ℕ := fun j => ⌊(1 - 4 * ε₁) * x j / 2⌋₊
  have hc : ∀ j, 2 * (c j : ℝ) ≤ (1 - 4 * ε₁) * x j ∧ (1 - 4 * ε₁) * x j ≤ 2 * (c j : ℝ) + 2 := by
    intro j
    have k1 := Nat.floor_le (hx0 j)
    have k2 := (Nat.lt_floor_add_one ((1 - 4 * ε₁) * x j / 2)).le
    constructor
    · simp only [c]; linarith
    · simp only [c]; linarith
  refine ⟨x, c, fun j => rfl, fun j hj => hlo _ (by omega), hlo _ le_rfl, fun j => ?_, fun j => ?_,
    fun j => ?_, fun j hj => ?_, by rw [h8]; ring, e2, e3⟩
  · simp only [x]
    gcongr
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (j + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  · have := hc j
    rw [abs_le]; constructor <;> linarith
  · have k1 := (hc j).1
    have : 0 ≤ x j := by simp only [x]; positivity
    have k2 : 0 ≤ ε₁ * x j := by positivity
    linarith
  · have k1 := (hc j).2
    have k2 : c₀ * Y / 4 ≤ x j := hlo _ (by omega)
    have k3 : ε₁ * x j ≤ 1 / 10 ^ 7 * x j := by
      have : 0 ≤ x j := by simp only [x]; positivity
      gcongr
    linarith

/-- The middle-range scale assumptions imply positivity and the stated relative bounds on the slack
and error parameters. -/
theorem mid_basic {l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ K₀ : ℝ} {m : ℕ}
    (h : MidConsts δ C₁ m₀ ε₁ c₀ ν γ₀ K₀) (F : MidFacts l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ m) :
    0 < ε₁ ∧ 0 < c₀ ∧ 0 < ν ∧ 0 < γ₀ ∧ ε₁ ≤ 1 / 10 ^ 7 ∧ 1000 ≤ ν * Y ∧
      ν * Y ≤ 1 / 10 ^ 7 * (m₀ * Y) ∧ c₀ * Y = m₀ * Y / 400 ∧ m₀ * Y ≤ Y ∧
      10 ^ 10 * Y ≤ m₀ * d ∧ 10 ^ 10 * Y ≤ d ∧ 10 ^ 4 * Y ≤ γ₀ * d ∧ ε₁ ≤ δ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := F
  have p1 : 0 < ε₁ := by rw [h6]; positivity
  have p2 : 0 < c₀ := by rw [h7]; positivity
  have p3 : 0 < ν := by rw [h8]; positivity
  have p4 : 0 < γ₀ := by rw [h9]; positivity
  have hε1 : ε₁ ≤ 1 / 10 ^ 7 := by rw [h6]; linarith
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast f6
  have hY1 : ν * Y ≤ 1 / 10 ^ 7 * (m₀ * Y) := by
    calc ν * Y = ε₁ * (m₀ * Y) / 40000 := by rw [h8, h7]; ring
      _ ≤ 1 / 10 ^ 7 * (m₀ * Y) / 40000 := by gcongr
      _ ≤ 1 / 10 ^ 7 * (m₀ * Y) := div_le_self (by positivity) (by norm_num)
  have hYγ : 10 ^ 4 * Y ≤ γ₀ * d := by
    calc 10 ^ 4 * Y = γ₀ * (10 ^ 4 / γ₀ * Y) := by field_simp
      _ ≤ _ := by gcongr
  have hYd : 10 ^ 10 * Y ≤ m₀ * d := by
    have e1 : γ₀ * d = m₀ * d / 10 ^ 6 := by rw [h9]; ring
    rw [e1] at hYγ; linarith
  have hd0 : 0 < d := by
    have : 0 < m₀ * d := by linarith
    exact pos_of_mul_pos_right this h4.le
  exact ⟨p1, p2, p3, p4, hε1, by linarith, hY1, by rw [h7]; ring, by
    calc m₀ * Y ≤ 1 * Y := by gcongr
      _ = Y := one_mul Y, hYd, hYd.trans (mul_le_of_le_one_left hd0.le h5), hYγ,
          by rw [h6]; linarith⟩

/- The condition for the main part. -/
private theorem mid_main {l d Y m₀ γ₀ P q16 t : ℝ} (h4 : 0 < m₀) (h5 : m₀ ≤ 1)
    (h9 : γ₀ = m₀ / 10 ^ 6)
    (hl : 1000 ≤ l) (hlY : l ≤ Y / 1000) (hY0 : 0 < Y) (hYd : 10 ^ 10 * Y ≤ m₀ * d)
    (hYd' : 10 ^ 10 * Y ≤ d) (hP1 : 49 / 50 * d ≤ P) (hq : P / 16 - 1 / 16 ≤ q16)
    (ht : t ≤ 2 * (γ₀ * d) + 2) :
    (10 * Y / (m₀ / 100 * Y) + 1) * (t + 48 * l) + 10 * Y + 48 * l + 1 ≤ q16 := by
  have e1 : 10 * Y / (m₀ / 100 * Y) = 1000 / m₀ := by field_simp; norm_num
  rw [e1]
  have e2 : (1000 / m₀ + 1) * (t + 48 * l) ≤ 1001 / m₀ * (2 * (γ₀ * d) + 2 + 48 * l) := by
    have h' : 1 ≤ 1 / m₀ := by rw [le_div_iff₀ h4]; linarith
    have e3 : 1001 / m₀ = 1000 / m₀ + 1 / m₀ := by ring
    have e4 : 0 ≤ 2 * (γ₀ * d) + 2 + 48 * l := by
      have : 0 ≤ γ₀ * d := by rw [h9]; have : 0 ≤ d := by linarith
                              positivity
      linarith
    rw [e3]
    calc (1000 / m₀ + 1) * (t + 48 * l) ≤ (1000 / m₀ + 1) * (2 * (γ₀ * d) + 2 + 48 * l) := by gcongr
      _ ≤ _ := by gcongr
  have e4 : 1001 / m₀ * (2 * (γ₀ * d) + 2 + 48 * l) =
      2002 / 10 ^ 6 * d + 1001 * ((2 + 48 * l) / m₀) := by
    rw [h9]; field_simp; ring
  have e5 : (2 + 48 * l) / m₀ ≤ d / 10 ^ 9 := by
    rw [div_le_iff₀ h4]; linarith
  linarith

/- The sum of the numbers of cycles of the pieces. -/
private theorem mid_sum {P : ℝ} {m : ℕ} {x : ℕ → ℝ} {c : ℕ → ℕ}
    (hP : 0 ≤ P) (x1 : ∀ j, x j = P / 2 ^ (j + 2))
    (x6 : ∀ j, 2 * (c j : ℝ) ≤ x j) : ((∑ j ∈ range m, c j : ℕ) : ℝ) ≤ P / 4 := by
  push_cast
  have e1 : ∑ j ∈ range m, (c j : ℝ) ≤ ∑ j ∈ range m, P / 2 / 2 ^ (j + 2) :=
    sum_le_sum fun j _ => by
      have := x6 j
      rw [x1] at this
      have e2 : P / 2 / 2 ^ (j + 2) = P / 2 ^ (j + 2) / 2 := by ring
      rw [e2]; linarith
  refine e1.trans ?_
  rw [sum_halves]
  have : 0 ≤ P / 2 / 2 ^ (m + 1) := by positivity
  linarith

/- The sizes of the exceptional sets. -/
private theorem mid_sets {δ γ₀ ν Y N : ℝ} {m : ℕ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 100) (hγ : 0 < γ₀)
    (hN : 0 < N) (hn1 : 10 ^ 6 ≤ δ * N) (hn2 : 4 ≤ γ₀ * N) (hνY : 0 ≤ ν * Y) :
    ∃ κ κ₀ N₃ : ℕ, δ * N / 500 ≤ κ ∧ (κ : ℝ) ≤ δ * N ∧ 2000 * (κ : ℝ) ≤ N ∧ 4 ≤ κ ∧ γ₀ * N ≤ κ₀ ∧
      (κ₀ : ℝ) ≤ γ₀ * N + 1 ∧ 4 ≤ κ₀ ∧ (N₃ : ℝ) * (m + 1) ≤ ν * Y ∧
        ν * Y ≤ ((N₃ : ℝ) + 1) * (m + 1) := by
  have hδn : δ * N ≤ 1 / 100 * N := by gcongr
  obtain ⟨κ, k1, k2⟩ : ∃ κ : ℕ, δ * N / 500 ≤ κ ∧ (κ : ℝ) ≤ δ * N / 500 + 1 :=
    ⟨⌈δ * N / 500⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨κ₀, k3, k4⟩ : ∃ κ₀ : ℕ, γ₀ * N ≤ κ₀ ∧ (κ₀ : ℝ) ≤ γ₀ * N + 1 :=
    ⟨⌈γ₀ * N⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have k5 : 4 ≤ κ := by
    have : (4 : ℝ) ≤ κ := by linarith
    exact_mod_cast this
  have k6 : 4 ≤ κ₀ := by
    have : (4 : ℝ) ≤ κ₀ := by linarith
    exact_mod_cast this
  have hm : (0 : ℝ) < m + 1 := by positivity
  refine ⟨κ, κ₀, ⌊ν * Y / (m + 1)⌋₊, k1, by linarith, by linarith, k5, k3, k4, k6, ?_, ?_⟩
  · rw [← le_div_iff₀ hm]; exact Nat.floor_le (by positivity)
  · rw [← div_le_iff₀ hm]; exact (Nat.lt_floor_add_one _).le

/- The conditions for a piece. -/
private theorem mid_piece {n κ N₃ : ℕ} {δ ε₁ c₀ ν Y l P X₀ : ℝ} {c : ℕ} (h1 : 0 < δ)
    (h2 : δ ≤ 1 / 100)
    (h6 : ε₁ = δ / 10 ^ 5) (p1 : 0 < ε₁) (k1 : δ * n / 500 ≤ κ) (k2 : (κ : ℝ) ≤ δ * n)
    (k3 : 2000 * (κ : ℝ) ≤ n) (k5 : 4 ≤ κ) (hl : 1000 ≤ l) (x2 : c₀ * Y / 4 ≤ X₀)
    (x5 : |2 * (c : ℝ) - (1 - 4 * ε₁) * X₀| ≤ 2) (x8 : 25 * (ν * Y) = ε₁ * (c₀ * Y / 4))
    (x9 : 10 ^ 6 * l ≤ ε₁ * (c₀ * Y / 4)) (j3 : 2 * (N₃ : ℝ) ≤ ν * Y)
    (hP : P * n = X₀) : PieceSize n κ c N₃ P ε₁ l δ := by
  have e1 : ε₁ * (c₀ * Y / 4) ≤ ε₁ * X₀ := by gcongr
  refine ⟨p1, by rw [h6]; linarith, h2, ?_, k2, k3, k5, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [h6]; refine le_trans (le_of_eq ?_) k1; ring
  · rw [hP]; linarith
  · rw [hP]; linarith
  · rw [hP]; linarith
  · rw [hP]; exact x5

/-- Under the middle-range hypotheses on the order and the two densities, there are integer cut
thresholds, a second-round degree bound and stage sizes satisfying the setup inequalities. -/
theorem exists_setupSize {l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ K₀ p₁ : ℝ} {m n : ℕ}
    (h : MidConsts δ C₁ m₀ ε₁ c₀ ν γ₀ K₀) (F : MidFacts l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ m)
    (hn1 : 10 ^ 6 ≤ δ * n) (hn2 : 4 ≤ γ₀ * n) (hln : l = Real.log n) (hd : d ≤ l ^ 70)
    (hp0 : 0 < p₁) (hp1 : p₁ ≤ 1) (hP1 : 49 / 50 * d ≤ p₁ * n) (hP2 : p₁ * n ≤ d) :
    ∃ (κ κ₀ N₃ : ℕ) (c : ℕ → ℕ), δ * n / 500 ≤ κ ∧ γ₀ * n ≤ κ₀ ∧ 4 ≤ κ ∧ 4 ≤ κ₀ ∧
      (N₃ : ℝ) * (m + 1) ≤ ν * Y ∧ ν * Y ≤ ((N₃ : ℝ) + 1) * (m + 1) ∧
      ∀ k : ℕ, d / 4 ≤ k → (k : ℝ) ≤ 3 / 5 * d → SetupSize n m k N₃ κ κ₀ c p₁ ε₁ l δ C₁
        (C₁ * √d) (p₁ / 2 ^ (m + 1) * n / 2) (m₀ / 4 * Y) (10 * Y) (m₀ / 100 * Y) := by
  obtain ⟨x, c, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ := exists_pieceDegrees h F hP1
  obtain ⟨p1, p2, p3, p4, hε1, hνY, hY1, hc₀Y, hm₀Y, hYd, hYd', hYγ, hεδ⟩ := mid_basic h F
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, -⟩ := h
  obtain ⟨f1, f2, -, -, -, f6, -, f8, -, -, f11, -, -⟩ := F
  have hn0 : (0 : ℝ) < n := by
    by_contra hno
    push Not at hno
    have : δ * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le hno
    linarith
  have hl0 : 0 < l := by linarith
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast f6
  have hlY : l ≤ Y / 1000 := by linarith
  have hd0 : 0 < d := by linarith
  obtain ⟨κ, κ₀, N₃, k1, k2, k2', k5, k3, k4, k6, j1, j2⟩ := mid_sets
    (m := m) (ν := ν) (Y := Y) h1 h2
    p4 hn0 hn1 hn2 (by linarith)
  refine ⟨κ, κ₀, N₃, c, k1, k3, k5, k6, j1, j2, fun k hk1 hk2 => ?_⟩
  have hN0 : (0 : ℝ) ≤ N₃ := Nat.cast_nonneg _
  have j3 : 2 * (N₃ : ℝ) ≤ ν * Y := by
    refine le_trans ?_ j1
    rw [mul_comm]; gcongr; linarith
  have j4 : (m : ℝ) * (2 * N₃ + 4) ≤ 3 * (ν * Y) := by
    have : (m : ℝ) * N₃ ≤ N₃ * (m + 1) := by rw [mul_comm]; gcongr; linarith
    linarith
  have hκ₀p : 2 * p₁ * (κ₀ : ℝ) ≤ 2 * (γ₀ * d) + 2 := by
    calc 2 * p₁ * (κ₀ : ℝ) ≤ 2 * p₁ * (γ₀ * n + 1) := by gcongr
      _ = 2 * (γ₀ * (p₁ * n)) + 2 * p₁ := by ring
      _ ≤ 2 * (γ₀ * d) + 2 := by gcongr; linarith
  have hκ₀q : 98 / 100 * (10 ^ 4 * Y) ≤ p₁ * κ₀ := by
    calc 98 / 100 * (10 ^ 4 * Y) ≤ 98 / 100 * (γ₀ * d) := by gcongr
      _ = γ₀ * (49 / 50 * d) := by ring
      _ ≤ γ₀ * (p₁ * n) := by gcongr
      _ = p₁ * (γ₀ * n) := by ring
      _ ≤ _ := by gcongr
  have hq16 : p₁ * n / 16 - 1 / 16 ≤ p₁ / 4 * ((n : ℝ) - 1) / 4 := by
    have : p₁ / 4 * ((n : ℝ) - 1) / 4 = p₁ * n / 16 - p₁ / 16 := by ring
    linarith
  have hxe : ∀ i : ℕ, p₁ / 2 ^ i * n = p₁ * n / 2 ^ i := fun i => by ring
  have hlast : p₁ * n / 2 ^ (m + 1) ≤ c₀ * Y := by
    calc p₁ * n / 2 ^ (m + 1) ≤ d / 2 ^ (m + 1) := by gcongr
      _ ≤ _ := f8
  have hpiece : ∀ j < m, PieceSize n κ (c j) N₃ (p₁ / 2 ^ (j + 2)) ε₁ l δ := fun j hj =>
    mid_piece h1 h2 h6 p1 k1 k2 k2' k5 f1 (x2 j hj) (x5 j) x8 x9 j3 (by rw [hxe, x1])
  have hmain := mid_main (t := 2 * p₁ * κ₀) h4 h5 h9 f1 hlY f2 hYd hYd' hP1 hq16 hκ₀p
  obtain ⟨P, hP⟩ : ∃ P, P = p₁ * n := ⟨_, rfl⟩
  rw [← hP] at x1 x3 x4 hP1 hP2 hlast hq16
  have hP0 : 0 ≤ P := by linarith
  have hsum := mid_sum (m := m) hP0 x1 x6
  have hld : P / 4 ≤ l ^ 80 := by
    calc P / 4 ≤ l ^ 70 := by linarith
      _ ≤ l ^ 80 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hxl : x (m - 1) = P / 2 ^ (m + 1) := by rw [x1, show m - 1 + 2 = m + 1 by omega]
  have hr4 : P / 2 ^ (m + 1) ≤ P / 4 := by rw [← hxl]; exact x4 _
  have e1 : ε₁ * (c₀ * Y / 4) ≤ δ * (P / 2 ^ (m + 1)) := by gcongr
  have hr' : p₁ / 2 ^ (m + 1) * n = P / 2 ^ (m + 1) := by rw [hxe, ← hP]
  rw [hr']
  have hsq : ∀ z : ℝ, z ≤ d → C₁ * √z ≤ C₁ * √d := fun z hz => by gcongr
  have hx0 : ∀ j, j + 1 ≤ m → 1000 * l ≤ x j := fun j hj => x10.trans (x2 j hj)
  refine ⟨f6, by rw [hr'], hp0, hpiece, h1, by rw [hr']; linarith, by rw [hr']; linarith,
    fun j hj => ⟨?_, ?_, hsq _ ?_⟩, fun j hj => ?_, ?_, ⟨?_, ?_, hsq _ ?_⟩, ?_, ?_, ?_,
      by positivity,
    by linarith, k6, hl0.le, ?_, ?_, hmain⟩
  · rw [← hln]; have := x7 j hj; have := hx0 j hj; linarith
  · rw [← hln]
    have := x6 j; have := x4 j
    linarith
  · have := x6 j; have := x4 j
    linarith
  · have e1 := x7 (j + 1) hj
    have e2 := x6 j
    have e3 : x (j + 1) = x j / 2 := by rw [x1, x1]; field_simp; ring
    rw [e3] at e1
    have e4 := hx0 j (by omega)
    linarith
  · have e1 := x6 (m - 1)
    rw [hxl] at e1
    linarith
  · rw [← hln]; linarith
  · rw [← hln]; linarith
  · linarith
  · have : ((∑ j ∈ range m, c j : ℕ) : ℝ) ≤ k := by linarith
    exact_mod_cast this
  · have e1 := x7 0 f6
    have e2 := x1 0
    have e3 : (0 : ℝ) ≤ ((∑ j ∈ range m, c j : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [e2] at e1
    have e4 : P / 2 ^ (0 + 2) = P / 4 := by norm_num
    rw [e4] at e1
    linarith
  · linarith
  · linarith
  · linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
