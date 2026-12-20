/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from the following development:
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/Criterion.lean
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Irrationality from integer linear forms

A real number is irrational if a sequence of nonzero integer linear forms in it tends to zero.
-/

public section

open Topology

/-- If nonzero errors `|qₙx − pₙ|` tend to zero, `x` is irrational. -/
theorem irrational_of_tendsto_int_linear_forms {x : ℝ} {p q : ℕ → ℤ}
    (herr : Filter.Tendsto (fun n => |(q n : ℝ) * x - (p n : ℝ)|) Filter.atTop
      (nhds 0))
    (hne : ∀ n, (q n : ℝ) * x - (p n : ℝ) ≠ 0) :
    Irrational x := by
  by_contra hx
  obtain ⟨r, rfl⟩ := exists_rat_of_not_irrational hx
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    exact_mod_cast r.num_div_den.symm
  have hval : ∀ n, ((|q n * r.num - p n * r.den| : ℤ) : ℝ)
      = (r.den : ℝ) * |(q n : ℝ) * (r : ℝ) - (p n : ℝ)| := by
    intro n
    rw [Int.cast_abs]
    have halg : ((q n * r.num - p n * r.den : ℤ) : ℝ)
        = (r.den : ℝ) * ((q n : ℝ) * (r : ℝ) - (p n : ℝ)) := by
      rw [hr]
      push_cast
      field_simp
    rw [halg, abs_mul, abs_of_pos hden_pos]
  have hlim : Filter.Tendsto (fun n => ((|q n * r.num - p n * r.den| : ℤ) : ℝ))
      Filter.atTop (nhds 0) := by
    simp only [hval]
    have h0 : (r.den : ℝ) * 0 = 0 := mul_zero _
    rw [← h0]
    exact herr.const_mul (r.den : ℝ)
  have hev : ∀ᶠ n in Filter.atTop,
      ((|q n * r.num - p n * r.den| : ℤ) : ℝ) < 1 :=
    hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hlt := hN N le_rfl
  have hne' : q N * r.num - p N * r.den ≠ 0 := by
    intro hcon
    apply hne N
    have hcast : ((|q N * r.num - p N * r.den| : ℤ) : ℝ) = 0 := by
      rw [hcon]; simp
    have h := hval N
    rw [hcast] at h
    have hden_ne : (r.den : ℝ) ≠ 0 := ne_of_gt hden_pos
    rcases mul_eq_zero.mp h.symm with h | h
    · exact absurd h hden_ne
    · exact abs_eq_zero.mp h
  have hge : (1 : ℝ) ≤ ((|q N * r.num - p N * r.den| : ℤ) : ℝ) := by
    have h1 : 1 ≤ |q N * r.num - p N * r.den| := Int.one_le_abs hne'
    exact_mod_cast h1
  linarith
