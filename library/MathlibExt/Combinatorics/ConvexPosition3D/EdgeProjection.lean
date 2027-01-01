/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Basic.Real.Basic

/-!
# Detecting missed half-spaces along a line

On an affine line, membership in each closed half-space is a convex condition on the line
parameter. Thus a pair of constraints already detects infeasibility.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set

/-- **Two inequalities witness that a line misses a wedge.** Let $g_0,g_1,g_2$ be affine real
functionals and let $L$ be an affine map from the real line to their common domain. If no point
of $L$ satisfies all three inequalities $g_i\ge0$, then there are distinct indices $i,j$ such
that no point of $L$ satisfies even the two inequalities $g_i\ge0$ and $g_j\ge0$. -/
public theorem exists_pair_of_line_misses_wedge {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Fin 3 → E →ᵃ[ℝ] ℝ) (L : ℝ →ᵃ[ℝ] E) (h : ¬ ∃ t, ∀ i, 0 ≤ g i (L t)) :
    ∃ i j, i ≠ j ∧ ¬ ∃ t, 0 ≤ g i (L t) ∧ 0 ≤ g j (L t) := by
  classical
  let F (i : Fin 3) : Set ℝ := (g i |>.comp L) ⁻¹' Ici 0
  by_contra! hpair
  apply h
  obtain ⟨t, ht⟩ := Convex.helly_theorem (𝕜 := ℝ) (F := F) (s := Finset.univ)
    (by norm_num) (fun i _ ↦ (convex_Ici _).affine_preimage _) (by
      intro I _ hI
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (by simpa using hI)
      obtain ⟨u, hi, hj⟩ := hpair i j hij
      exact ⟨u, by simpa [F] using And.intro hi hj⟩)
  exact ⟨t, fun i ↦ mem_iInter₂.mp ht i (Finset.mem_univ i)⟩

end MathlibExt.Combinatorics.ConvexPosition3D
