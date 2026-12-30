/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CentralPathCurvatureIntegralOWR783Problem004

namespace MathlibExtTest.Analysis.CentralPathCurvatureIntegralOWR783Problem004

open MathlibExt.Analysis.CentralPathCurvatureIntegralOWR783Problem004Wanted
open MathlibExt.Analysis.LPBarrier
open Matrix MeasureTheory Set

private noncomputable def constraint : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 1

private noncomputable def cost (i : Fin 2) : ℝ := 1 + i.val

-- The two variables compete for a common resource and have distinct unit costs.
example :
    ∃ (x s : ℝ → Fin 2 → ℝ) (y : ℝ → Fin 1 → ℝ),
      (∀ t, 0 < t → IsCentralPathPoint constraint (fun _ ↦ 2) cost t (x t) (y t) (s t)) ∧
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (curvature x s t / t)) < ⊤ := by
  have hA : constraint.rank = 1 := by
    suffices Function.Surjective constraint.mulVec by
      simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp this
    intro w
    refine ⟨fun _ ↦ w 0 / 2, funext fun i ↦ ?_⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [constraint, Matrix.mulVec, dotProduct]
    ring
  have hpos (i : Fin 2) : 0 < cost i := by
    unfold cost
    positivity
  have hass : StandingAssumptions constraint (fun _ ↦ 2) cost :=
    ⟨hA, ⟨fun _ ↦ 1, fun _ ↦ one_pos, by
      ext i
      norm_num [constraint, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
      0, cost, hpos, by simp⟩
  have hpath (t : ℝ) : ∃ x y s,
      0 < t → IsCentralPathPoint constraint (fun _ ↦ 2) cost t x y s := by
    by_cases ht : 0 < t
    · obtain ⟨x, y, s, _, _, _, h, _⟩ :=
        existsUnique_centralPath constraint (fun _ ↦ 2) cost hass t ht
      exact ⟨x, y, s, fun _ ↦ h⟩
    · exact ⟨0, 0, 0, fun h ↦ (ht h).elim⟩
  choose x y s hp using hpath
  obtain ⟨C, _, hC⟩ := curvatureIntegralBigO_holds
  exact ⟨x, s, y, hp, (hC 1 2 constraint (fun _ ↦ 2) cost hass x s y hp).trans_lt
    ENNReal.ofReal_lt_top⟩

end MathlibExtTest.Analysis.CentralPathCurvatureIntegralOWR783Problem004
