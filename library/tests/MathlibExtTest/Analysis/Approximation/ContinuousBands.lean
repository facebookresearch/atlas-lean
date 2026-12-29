/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.ContinuousBands
import MathlibExt.Topology.BaireOnePopcornDirichlet
import Mathlib.Topology.Instances.Irrational
import Mathlib.Analysis.Normed.Module.Convex

open Set Filter MathlibExt.ContinuousBands
open scoped Topology

namespace ContinuousBandsTest

private noncomputable abbrev dirichlet : ℝ → ℝ := (range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ)

private lemma unit_range (x : ℝ) : dirichlet x ∈ Icc 0 1 := by
  by_cases h : x ∈ range ((↑) : ℚ → ℝ) <;> simp [dirichlet, h]

private lemma bounded (x : ℝ) : |dirichlet x| ≤ 1 := by
  rw [abs_of_nonneg (unit_range x).1]; exact (unit_range x).2

private lemma upper (x : ℝ) : limsup dirichlet (𝓝 x) = 1 := by
  apply le_antisymm
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le _ fun y ↦ (unit_range y).1)
      (Eventually.of_forall fun y ↦ (unit_range y).2)
  · apply le_limsup_of_frequently_le _ (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun y ↦ (unit_range y).2))
    exact (mem_closure_iff_frequently.mp (Rat.denseRange_cast x)).mono fun y hy ↦ by
      simp [dirichlet, hy]

private lemma lower (x : ℝ) : liminf dirichlet (𝓝 x) = 0 := by
  apply le_antisymm
  · apply liminf_le_of_frequently_le _ (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun y ↦ (unit_range y).1))
    exact (mem_closure_iff_frequently.mp (dense_irrational x)).mono fun y hy ↦ by
      have h : y ∉ range ((↑) : ℚ → ℝ) := hy
      simp [dirichlet, h]
  · exact le_liminf_of_le (isCoboundedUnder_ge_of_le _ fun y ↦ (unit_range y).2)
      (Eventually.of_forall fun y ↦ (unit_range y).1)

private lemma optimal : IsLeast {r : ℝ | 0 ≤ r ∧ ∃ g : C(ℝ, ℝ), ∀ x, |g x - dirichlet x| ≤ r}
    (1 / 2) := by
  simpa only [upper, lower, sub_zero, range_const, csSup_pair, sup_eq_right.mpr (by norm_num :
    (0 : ℝ) ≤ 1 / 2)] using least_error bounded

-- Illustrate the pointwise approximation credited to Jiří Lebl, Basic Analysis I, v6.3,
-- §6.2, Exercise 6.2.17, p. 245, using the existing Baire-one sequence on main. In contrast,
-- continuous functions cannot beat uniform error 1/2 even though that error is attained.
example : (∃ u : ℕ → ℝ → ℝ, (∀ n, IsBaireOne (u n)) ∧
    ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (dirichlet x))) ∧
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ g : C(ℝ, ℝ), ∀ x, |g x - dirichlet x| ≤ r} (1/2) :=
  ⟨Real.exists_isBaireOne_tendsto_indicator_rat, optimal⟩

-- At the sharp error even the individual values of an approximant are forced.
example (g : C(ℝ, ℝ)) : (∀ x, |g x - dirichlet x| ≤ 1/2) ↔ ∀ x, g x = 1/2 := by
  rw [error_iff_envelopes bounded]; constructor
  · intro h x; have a := h x; rw [upper, lower] at a; linarith [a.1, a.2]
  · intro h x; rw [upper, lower, h]; constructor <;> norm_num

-- A single prescribed value can raise the best error from 1/2 to two. Both the lower bound
-- and its attainment follow from the closed-trace criterion.
example (r : ℝ) : (∃ g : C(ℝ, ℝ), g.restrict {0} = ContinuousMap.const _ (2 : ℝ) ∧
    ∀ x, |g x - dirichlet x| ≤ r) ↔ 2 ≤ r := by
  rw [prescribed_iff bounded isClosed_singleton]; constructor
  · rintro ⟨_, h⟩; have a := (h ⟨0, rfl⟩).2; simp only [lower, zero_add] at a; exact a
  · intro h; refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [upper, lower]; linarith
    · rw [upper, lower]; change 1-r ≤ 2 ∧ 2 ≤ 0+r; constructor <;> linarith

-- At error one, any [0,1]-valued continuous data on *any* closed set can be retained.
example {A : Set ℝ} (hA : IsClosed A) (p : C(A, ℝ)) (hp : ∀ x, p x ∈ Icc 0 1) :
    ∃ g : C(ℝ, ℝ), g.restrict A = p ∧ ∀ x, |g x - dirichlet x| ≤ 1 := by
  apply (prescribed_iff bounded hA p 1).mpr
  exact ⟨fun x ↦ by rw [upper, lower]; norm_num, fun x ↦ by simpa [upper, lower] using hp x⟩

-- A missing pointwise error bound on the trace is not the only obstruction: at the rational
-- point 0 its prescribed value 1 agrees with the target itself, yet cannot be held at error 1/2.
example : dirichlet 0 = 1 ∧ ¬ ∃ g : C(ℝ, ℝ), g.restrict {0} = ContinuousMap.const _ (1 : ℝ) ∧
    ∀ x, |g x - dirichlet x| ≤ 1/2 := by
  refine ⟨by simp [dirichlet, show (0 : ℝ) ∈ range ((↑) : ℚ → ℝ) from ⟨0, by simp⟩], ?_⟩
  intro H; have band := ((prescribed_iff bounded isClosed_singleton _ _).mp H).2 ⟨0,rfl⟩
  rw [upper, lower] at band; have h : (1 : ℝ) ≤ 0 + 1/2 := band.2; norm_num at h

-- On an empty space zero is the attained least nonnegative tolerance, not a negative sentinel.
example (f : Empty → ℝ) : IsLeast {r : ℝ | 0 ≤ r ∧ ∃ g : C(Empty, ℝ), ∀ x, |g x - f x| ≤ r} 0 := by
  simpa [Set.range_eq_empty, csSup_singleton] using least_error (f := f) (M := 0) (fun x ↦ x.elim)

end ContinuousBandsTest
