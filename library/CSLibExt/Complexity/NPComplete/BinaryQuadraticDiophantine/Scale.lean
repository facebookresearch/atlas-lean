/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.LinearCombination

/-!
# Scales for binary quadratic certificates

Only the completeness argument chooses approximants. The certificate checker will need just
integer arithmetic for comparisons with a real quadratic number.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine

open Zsqrtd

variable {D : ℤ} {B : ℕ}

/-- Evaluate `u + r√D` at the nonnegative square root, taking `√D = 0` when `D < 0`. -/
noncomputable def value (z : ℤ√D) : ℝ := z.re + z.im * Real.sqrt D

/-- Size hypotheses for approximation: `B ≥ 100`, `D` positive and nonsquare, `2D + 1 ≤ B`. -/
def ScaleBound (B : ℕ) (D : ℤ) : Prop :=
  100 ≤ B ∧ 0 < D ∧ 2 * D + 1 ≤ B ∧ ∀ j : ℤ, D ≠ j * j

/-- An element with `0 < |norm| ≤ B` and real value at least `B^12`. -/
def Large (B : ℕ) (z : ℤ√D) : Prop :=
  z.norm ≠ 0 ∧ |z.norm| ≤ B ∧ (B : ℝ) ^ 12 ≤ value z

/-- Coordinate congruence of two rows modulo an integer. -/
def Matches (m : ℤ) (v w : ℤ√D) : Prop := (m : ℤ√D) ∣ v - w

/-- By `Zsqrtd.intCast_dvd`, matching modulo `m` means that `m` divides both coordinate
differences. -/
theorem matches_iff {m : ℤ} {v w : ℤ√D} : Matches m v w ↔
    m ∣ v.re - w.re ∧ m ∣ v.im - w.im := by
  rw [Matches, intCast_dvd, re_sub, im_sub]

/-- For `D ≥ 0`, `value` agrees with `Zsqrtd.toReal`, by `Zsqrtd.toReal_apply`. -/
theorem value_eq (hD : 0 ≤ D) (v : ℤ√D) : value v = toReal hD v := by
  rfl

/-- For `D ≥ 0` the product of the values of `v` and its conjugate is the norm, by
`Zsqrtd.norm_eq_mul_conj`. -/
theorem value_prod (hD : 0 ≤ D) (v : ℤ√D) : value v * value (star v) = v.norm := by
  rw [value_eq hD, value_eq hD, ← map_mul, ← norm_eq_mul_conj, map_intCast]

/-- For `D > 0`, if the values of `v` and its conjugate both have absolute value at most the
integer `C`, so do both coordinates. -/
theorem coords_le (hD : 0 < D) (v : ℤ√D) {C : ℤ}
    (h : |value v| ≤ C) (h' : |value (star v)| ≤ C) :
    |v.re| ≤ C ∧ |v.im| ≤ C := by
  have hs : 1 ≤ Real.sqrt (D : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ D by omega))
  simp only [value, re_star, im_star, Int.cast_neg, neg_mul, abs_le] at h h'
  have ha : |(v.re : ℝ)| ≤ C := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |(v.im : ℝ) * Real.sqrt D| ≤ C := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  have hi := (le_mul_of_one_le_right (abs_nonneg _) hs).trans hb
  exact_mod_cast And.intro ha hi

/-- Under `ScaleBound B D`, for every positive integer `n`, Dirichlet approximation
(`Real.exists_int_int_abs_mul_sub_le`) gives an element of nonzero norm of absolute value at
most `B` and real value in `[n, Bn]`. -/
theorem exists_scale (h : ScaleBound B D) {n : ℕ} (hn : 0 < n) :
    ∃ v : ℤ√D, v.norm ≠ 0 ∧ |v.norm| ≤ B ∧ (n : ℝ) ≤ value v ∧
      value v ≤ (B : ℝ) * n := by
  obtain ⟨_, hD, hB, hd⟩ := h
  obtain ⟨j, k, hk, hkn, ha⟩ := Real.exists_int_int_abs_mul_sub_le (Real.sqrt D) hn
  let v : ℤ√D := ⟨j, k⟩
  have hv : v.norm ≠ 0 := mt (norm_eq_zero hd v).mp fun e =>
    hk.ne' (congrArg Zsqrtd.im e)
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h4 : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hs := Real.one_le_sqrt.mpr h1
  have hsq : Real.sqrt D ≤ (D : ℝ) := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ D by linarith)]
  have hB' : 2 * (D : ℝ) + 1 ≤ B := by exact_mod_cast hB
  have he := abs_le.mp (ha.trans (show 1 / ((n : ℝ) + 1) ≤ 1 by
    rw [div_le_iff₀ (by positivity)]
    linarith))
  have hp : 0 < value v := by
    change 0 < (j : ℝ) + k * Real.sqrt D
    nlinarith
  have hu : value v ≤ (B : ℝ) * n := by
    change (j : ℝ) + k * Real.sqrt D ≤ _
    nlinarith [mul_le_mul h4 hsq (Real.sqrt_nonneg _) (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_right hB' (Nat.cast_nonneg n)]
  have hnrm : |(v.norm : ℝ)| * (n + 1) ≤ value v := by
    rw [← value_prod hD.le, abs_mul, abs_of_pos hp, mul_assoc]
    apply mul_le_of_le_one_right hp.le
    rw [value, re_star, im_star, Int.cast_neg, neg_mul, ← sub_eq_add_neg, abs_sub_comm]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mp ha
  have hlow : (1 : ℝ) ≤ |(v.norm : ℝ)| := by
    exact_mod_cast (show 1 ≤ |v.norm| by have := abs_pos.mpr hv; omega)
  have hhigh : |(v.norm : ℝ)| ≤ B := by
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < n + 1)
    exact hnrm.trans (hu.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) B]))
  exact ⟨v, hv, by exact_mod_cast hhigh, by nlinarith, hu⟩

end MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine
