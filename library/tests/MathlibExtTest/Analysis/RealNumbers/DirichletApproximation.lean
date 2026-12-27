/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.DirichletApproximation
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Best uniform error and the exceptional set at equality -/

open Real Set

namespace DirichletApproximationTest

private abbrev A := range (Rat.cast : ℚ → ℝ)

-- At the optimal bound, the allowed strip collapses to the single midpoint.
example {g h : ℝ → ℝ} (hg : MonotoneOn g (Icc (-2) 3)) (hh : MonotoneOn h (Icc (-2) 3))
    (he : ∀ x ∈ Icc (-2) 3, |A.indicator (fun _ ↦ (1 : ℝ)) x - (g x - h x)| ≤ 1 / 2) :
    {x | x ∈ Ioo (-2 : ℝ) 3 ∧ g x - h x ≠ 1 / 2}.Countable := by
  have H := countable_indicator_sub_monotone_outside_strip (A := A)
    Rat.denseRange_cast dense_irrational hg hh he
  apply H.mono
  rintro x ⟨hx, hne⟩
  refine ⟨hx, fun hstrip ↦ ?_⟩
  exact hne (by linarith [hstrip.1, hstrip.2])

-- The reverse indicator (one on irrationals) has an attainable error of one half as well.
example : ∃ g h : ℝ → ℝ, MonotoneOn g (Icc 2 3) ∧ MonotoneOn h (Icc 2 3) ∧
    ∀ x ∈ Icc 2 3, |Aᶜ.indicator (fun _ ↦ (1 : ℝ)) x - (g x - h x)| ≤ 1 / 2 := by
  have hc : Dense (Aᶜ)ᶜ := by rw [compl_compl]; exact Rat.denseRange_cast
  exact (isLeast_indicator_sub_monotone_error (A := Aᶜ) dense_irrational hc
    (by norm_num : (2 : ℝ) < 3)).1

example : ¬ ∃ g h : ℝ → ℝ, MonotoneOn g (Icc 2 3) ∧ MonotoneOn h (Icc 2 3) ∧
    ∀ x ∈ Icc 2 3, |A.indicator (fun _ ↦ (1 : ℝ)) x - (g x - h x)| ≤ 1 / 3 := by
  intro H
  have bad := (isLeast_indicator_sub_monotone_error (A := A) Rat.denseRange_cast dense_irrational
    (by norm_num : (2 : ℝ) < 3)).2 H
  norm_num at bad

-- Nondegeneracy matters: on {0}, the rational indicator is the constant one.
example : EqOn (A.indicator (fun _ ↦ (1 : ℝ))) (fun _ ↦ 1 - 0) (Icc 0 0) := by
  intro x hx
  have hx₀ : x = 0 := le_antisymm hx.2 hx.1
  subst x
  have hh : (0 : ℝ) ∈ A := ⟨0, by simp⟩
  rw [indicator_of_mem hh]
  norm_num

-- In particular the printed indicator cannot be the difference of two strictly increasing maps.
example : ¬ ∃ g h : ℝ → ℝ, StrictMonoOn g (Icc 0 1) ∧ StrictMonoOn h (Icc 0 1) ∧
    EqOn (A.indicator (fun _ ↦ (1 : ℝ))) (g - h) (Icc 0 1) := by
  rintro ⟨g, h, hg, hh, he⟩
  exact not_exists_rat_indicator_eq_sub_monotoneOn ⟨g, h, hg.monotoneOn, hh.monotoneOn, he⟩

end DirichletApproximationTest
