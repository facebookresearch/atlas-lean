/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PellRotatedSquarePellShiftedNormBijOnIci
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the shifted Pell norm beyond its last crossing

The last crossing attains the bound, and every value above the bound has a unique preimage
on the closed ray starting at that crossing.

Source: Kun Yi Ong and Eddie Shahril Bin Ismail, *Integer Solutions of Pell Equation in a Closed
Rotated Square Region*, INTEGERS 25 (2025), Article A112, Lemma 3.7.
-/

namespace MathlibExtTest.NumberTheory.PellRotatedSquarePellShiftedNormBijOnIci

open MetaMathlibExt

example {D : ℤ} {w : Pell.Solution₁ D} (hw : Pell.IsFundamental w) (a b : ℤ)
    {i j : ℤ} (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) :
    let x₁ : ℝ := sSup {y : ℝ | 0 ≤ y ∧
      pellShiftedNorm D w.x w.y a b i j y = pellShiftBound D a b}
    pellShiftedNorm D w.x w.y a b i j x₁ = pellShiftBound D a b := by
  intro x₁
  obtain ⟨_, hmono, hbij⟩ := pellShiftedNorm_bijOn_Ici hw a b hi hj
  obtain ⟨x, hx, hfx⟩ := hbij.surjOn (Set.mem_Ici.mpr le_rfl)
  have hlo := hbij.mapsTo (Set.mem_Ici.mpr (le_refl x₁))
  have hhi := hmono.monotoneOn (Set.mem_Ici.mpr (le_refl x₁)) hx hx
  exact le_antisymm (hhi.trans_eq hfx) hlo

example {D : ℤ} {w : Pell.Solution₁ D} (hw : Pell.IsFundamental w) (a b : ℤ)
    {i j : ℤ} (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1)
    {y : ℝ} (hy : pellShiftBound D a b ≤ y) :
    let x₁ : ℝ := sSup {z : ℝ | 0 ≤ z ∧
      pellShiftedNorm D w.x w.y a b i j z = pellShiftBound D a b}
    ∃! x, x₁ ≤ x ∧ pellShiftedNorm D w.x w.y a b i j x = y := by
  intro x₁
  have hbij := (pellShiftedNorm_bijOn_Ici hw a b hi hj).2.2
  obtain ⟨x, hx, hfx⟩ := hbij.surjOn hy
  refine ⟨x, ⟨hx, hfx⟩, ?_⟩
  intro z hz
  exact hbij.injOn hz.1 hx (hz.2.trans hfx.symm)

private def pellTwo : Pell.Solution₁ 2 := .mk 3 2 (by norm_num)

private theorem pellTwo_isFundamental : Pell.IsFundamental pellTwo := by
  refine ⟨by decide, by decide, fun {b} hb => ?_⟩
  have hne : b.x ≠ 2 := by
    intro hx
    have h := b.prop
    norm_num [hx] at h
    omega
  change 3 ≤ b.x
  omega

example :
    {p : ℤ × ℤ | p.1 ^ 2 - 2 * p.2 ^ 2 = 1 ∧ ((|p.1| + |p.2| : ℤ) : ℝ) ≤ 1 / 2} = ∅ := by
  exact (pell_solutions_in_rotated_square pellTwo_isFundamental (1 / 2)).1 (by norm_num)

-- Independently, the only lattice point below radius 1 is the origin, which fails Pell's equation.
example :
    {p : ℤ × ℤ | p.1 ^ 2 - 2 * p.2 ^ 2 = 1 ∧ ((|p.1| + |p.2| : ℤ) : ℝ) ≤ 1 / 2} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y⟩ ⟨heq, hbound⟩
  have hlt : ((|x| + |y| : ℤ) : ℝ) < 1 := hbound.trans_lt (by norm_num)
  have hsum : |x| + |y| < (1 : ℤ) := by exact_mod_cast hlt
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have habsx : |x| = 0 := by omega
  have habsy : |y| = 0 := by omega
  simp [abs_eq_zero.mp habsx, abs_eq_zero.mp habsy] at heq

private def pointsAtFive : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (3, 2), (3, -2), (-3, 2), (-3, -2)}

-- Enumerate the bounded integer pairs independently of the signed-power characterization.
private theorem squareAtFive :
    {p : ℤ × ℤ | p.1 ^ 2 - 2 * p.2 ^ 2 = 1 ∧ ((|p.1| + |p.2| : ℤ) : ℝ) ≤ 5} =
      ↑pointsAtFive := by
  ext p
  constructor
  · rcases p with ⟨x, y⟩
    rintro ⟨heq, hbound⟩
    change x ^ 2 - 2 * y ^ 2 = 1 at heq
    have hs : |x| + |y| ≤ (5 : ℤ) := by exact_mod_cast hbound
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp (show |x| ≤ 5 by linarith [abs_nonneg y])
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp (show |y| ≤ 5 by linarith [abs_nonneg x])
    interval_cases x <;> interval_cases y <;> norm_num at heq <;>
      norm_num [pointsAtFive, Finset.mem_insert, Finset.mem_singleton]
  · intro h
    simp only [Finset.mem_coe, pointsAtFive, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

example :
    {p : ℤ × ℤ | p.1 ^ 2 - 2 * p.2 ^ 2 = 1 ∧ ((|p.1| + |p.2| : ℤ) : ℝ) ≤ 5}.ncard = 6 := by
  rw [squareAtFive, Set.ncard_coe_finset]
  decide

-- The public interpolation API supplies the cutoff t = 1 exactly at radius 5.
example :
    {p : ℤ × ℤ | p.1 ^ 2 - 2 * p.2 ^ 2 = 1 ∧ ((|p.1| + |p.2| : ℤ) : ℝ) ≤ 5}.ncard = 6 := by
  obtain ⟨hu, hv⟩ := pellU_pellV_natCast pellTwo_isFundamental 1
  have hsum : pellU 2 pellTwo.x pellTwo.y 1 + pellV 2 pellTwo.x pellTwo.y 1 = 5 := by
    simpa only [Nat.cast_one, pow_one, pellTwo, Pell.Solution₁.x_mk, Pell.Solution₁.y_mk] using
      (congrArg₂ (· + ·) hu hv).trans (by norm_num [pellTwo])
  have h := (pell_solutions_in_rotated_square pellTwo_isFundamental 5).2
    1 (by norm_num) (by norm_num) hsum
  simpa using h.2

end MathlibExtTest.NumberTheory.PellRotatedSquarePellShiftedNormBijOnIci
