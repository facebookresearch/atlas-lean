/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Integer windows centered on a Fourier frequency

The radius is the integer part of half the prescribed diameter. This handles even and
odd diameters uniformly when testing the nearest multiple of a denominator.
-/

open Finset

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- Integers at distance at most `d/2` from the center `h`, with both endpoints included. -/
@[expose] public def centeredWindow (h : ℤ) (d : ℕ) : Finset ℤ :=
  Icc (h - (d / 2 : ℕ)) (h + (d / 2 : ℕ))

/-- Exact membership test for the integer window, without rounding a real radius. -/
public theorem mem_centeredWindow {h x : ℤ} {d : ℕ} :
    x ∈ centeredWindow h d ↔ 2 * (x - h).natAbs ≤ d := by
  have he : (x - h).natAbs ≤ d / 2 ↔ |x - h| ≤ ((d / 2 : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs, Nat.cast_le]
  rw [centeredWindow, mem_Icc]
  constructor
  · rintro ⟨hl, hu⟩
    have ht := he.mpr (abs_le.mpr ⟨by omega, by omega⟩)
    omega
  · intro hx
    have ht := abs_le.mp (he.mp (by omega))
    omega

/-- Any two members of a centered integer window are separated by at most its diameter. -/
public theorem centeredWindow_diameter {h : ℤ} {d : ℕ} {x y : ℤ}
    (hx : x ∈ centeredWindow h d) (hy : y ∈ centeredWindow h d) : (x - y).natAbs ≤ d := by
  obtain ⟨hxl, hxu⟩ := mem_Icc.mp hx
  obtain ⟨hyl, hyu⟩ := mem_Icc.mp hy
  have he : |x - y| ≤ (d : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  rwa [← Int.natCast_natAbs, Nat.cast_le] at he

/-- If `d < 2|h| ≤ P` and `d < P`, the centered window about `h` contains no multiple of `P`. -/
public theorem not_dvd_of_mem_centeredWindow {h x : ℤ} {d P : ℕ}
    (hx : x ∈ centeredWindow h d) (hlo : d < 2 * h.natAbs) (hhi : 2 * h.natAbs ≤ P)
    (hd : d < P) : ¬(P : ℤ) ∣ x := by
  have hm := mem_centeredWindow.mp hx
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp only [zero_sub, Int.natAbs_neg] at hm
    omega
  intro hdiv
  have hle : P ≤ x.natAbs := Int.natAbs_le_of_dvd_ne_zero hdiv hx₀
  have htri := Int.natAbs_add_le (x - h) h
  rw [sub_add_cancel] at htri
  omega

/-- If no multiple of `n > 0` occurs in the window of diameter `d` about `h`, then twice
`n` times the distance from `h/n` to the nearest integer is greater than `d`. -/
public theorem centeredWindow_gap {n d : ℕ} {h : ℤ} (hn : 0 < n)
    (hmiss : ¬∃ w ∈ centeredWindow h d, (n : ℤ) ∣ w) :
    (d : ℝ) < 2 * n * |(h : ℝ) / n - round ((h : ℝ) / n)| := by
  let z := round ((h : ℝ) / n)
  have hnot : z * (n : ℤ) ∉ centeredWindow h d := fun hw ↦ hmiss ⟨_, hw, dvd_mul_left ..⟩
  have hg := lt_of_not_ge (mt mem_centeredWindow.mpr hnot)
  have hg' : (d : ℝ) < 2 * |(z : ℝ) * n - h| := by
    exact_mod_cast (show (d : ℤ) < 2 * |z * (n : ℤ) - h| by
      rw [← Int.natCast_natAbs]; exact_mod_cast hg)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [abs_sub_comm, show (h : ℝ) - z * n = ((h : ℝ) / n - z) * n by field_simp,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hg'
  change (d : ℝ) < 2 * n * |(h : ℝ) / n - z|
  linarith

end MathlibExt.NumberTheory.CrootUnitFractions
