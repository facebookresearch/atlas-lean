/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.BaireOnePopcornDirichlet

open Filter Set Topology

open Classical in
/-- The popcorn function written with reduced denominators on the whole line. -/
private noncomputable def popcorn (x : ℝ) : ℝ :=
  if h : ∃ r : ℚ, (r : ℝ) = x then 1 / (Classical.choose h).den else 0

-- The popcorn function itself, given by a formula, is a pointwise limit of continuous maps.
example : IsBaireOne (fun x : Icc (0 : ℝ) 1 ↦ popcorn x) := by
  refine Real.isBaireOne_popcorn_Icc popcorn (fun r _ _ ↦ ?_) (fun x _ hx ↦ ?_)
  · unfold popcorn
    split_ifs with h
    · rw [Rat.cast_injective (Classical.choose_spec h)]
    · exact absurd ⟨r, rfl⟩ h
  · unfold popcorn
    split_ifs with h
    · obtain ⟨r, rfl⟩ := h
      exact absurd ⟨r, rfl⟩ hx
    · rfl

-- Values off the unit interval are irrelevant: a function equal to `7` there still qualifies.
example (f : ℝ → ℝ) (hrat : ∀ r : ℚ, 0 ≤ r → r ≤ 1 → f r = 1 / r.den)
    (hirr : ∀ x ∈ Icc (0 : ℝ) 1, Irrational x → f x = 0) :
    IsBaireOne (fun x : Icc (0 : ℝ) 1 ↦ (Icc (0 : ℝ) 1).piecewise f (fun _ ↦ 7) x) := by
  convert Real.isBaireOne_popcorn_Icc f hrat hirr using 2 with x
  exact piecewise_eq_of_mem _ _ _ x.2

-- The approximating functions of the Dirichlet function converge to `1` at `1 / 3`.
example : ∃ g : ℕ → ℝ → ℝ, (∀ m, IsBaireOne (g m)) ∧
    Tendsto (fun m ↦ g m (1 / 3)) atTop (𝓝 1) := by
  obtain ⟨g, hg, hlim⟩ := Real.exists_isBaireOne_tendsto_indicator_rat
  refine ⟨g, hg, ?_⟩
  have h := hlim (1 / 3)
  rwa [indicator_of_mem (mem_range.2 ⟨(1 / 3 : ℚ), by push_cast; ring⟩)] at h

-- On the unit interval, no sequence of continuous functions converges to the Dirichlet function.
example (u : ℕ → Icc (0 : ℝ) 1 → ℝ) (hu : ∀ n, Continuous (u n)) :
    ¬ ∀ x : Icc (0 : ℝ) 1, Tendsto (fun n ↦ u n x) atTop
      (𝓝 ((range ((↑) : ℚ → ℝ)).indicator 1 (x : ℝ))) :=
  fun h ↦ Real.not_isBaireOne_indicator_rat_Icc ⟨u, hu, h⟩
