/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Economics.Preference.TemptationDrivenPreferences
import Mathlib.Tactic.NormNum

namespace TemptationDrivenPreferences

open Convexity MathlibExt.Economics MathlibExt.Economics.ExpectedUtility

private noncomputable def sure (b : Fin 2) : Menu (Fin 2) :=
  ⟨{StdSimplex.single b},
    ((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).isInducing.isClosed_iff).mpr
      ⟨{fun i => (StdSimplex.single (R := ℝ) b).weights i}, isClosed_singleton, by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => StdSimplex.ext (DFunLike.ext' h), fun h => by rw [h]⟩⟩,
    Set.singleton_nonempty _⟩

private def twoStates (i b : Fin 2) : ℝ := if i = b then 1 else 0

private def noNegativeStates : Fin 0 → Fin 2 → ℝ := Fin.elim0

private noncomputable def prefersValue : Preference (Menu (Fin 2)) where
  R x y := menuValue twoStates noNegativeStates y ≤ menuValue twoStates noNegativeStates x
  complete _ _ := le_total _ _
  trans hxy hyz := hyz.trans hxy

private lemma sure_value (b : Fin 2) : menuValue twoStates noNegativeStates (sure b) = 1 := by
  fin_cases b <;>
    norm_num [menuValue, sure, Fin.sum_univ_two, expectedUtility_single, twoStates]

private lemma both_value : menuValue twoStates noNegativeStates ((sure 0).union (sure 1)) = 2 := by
  norm_num [menuValue, maxEU_union, sure, Fin.sum_univ_two, expectedUtility_single, twoStates]

-- Each singleton gets one unit, but their union gets one from each positive state.
example : IsFiniteAdditiveEURepresentation prefersValue twoStates noNegativeStates ∧
    ¬ PositiveSetBetweenness prefersValue := by
  refine ⟨fun _ _ => Iff.rfl, ?_⟩
  intro h
  have h01 : prefersValue.R (sure 0) (sure 1) := by
    change menuValue twoStates noNegativeStates (sure 1) ≤
      menuValue twoStates noNegativeStates (sure 0)
    rw [sure_value, sure_value]
  have hUnion := h (sure 0) (sure 1) h01
  change menuValue twoStates noNegativeStates ((sure 0).union (sure 1)) ≤
    menuValue twoStates noNegativeStates (sure 0) at hUnion
  rw [both_value, sure_value] at hUnion
  norm_num at hUnion

-- Adding an identically zero positive state preserves a representation with no positive states.
example {P : Preference (Menu (Fin 2))} {J : ℕ} {v : Fin J → Fin 2 → ℝ}
    (h : IsFiniteAdditiveEURepresentation P (Fin.elim0 : Fin 0 → Fin 2 → ℝ) v) :
    IsFiniteAdditiveEURepresentation P (fun (_ : Fin 1) (_ : Fin 2) => 0) v := by
  have hzero (x : Menu (Fin 2)) :
      sSup (expectedUtility (fun _ : Fin 2 => 0) '' x.lotteries) = 0 := by
    obtain ⟨p, hp, he⟩ := (x.expectedUtility_isGreatest (fun _ => 0)).1
    simpa [expectedUtility] using he.symm
  intro x y
  simpa [menuValue, hzero] using h x y

end TemptationDrivenPreferences
