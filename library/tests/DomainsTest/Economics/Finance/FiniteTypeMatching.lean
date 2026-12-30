/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Finance.FiniteTypeMatching
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Population Set

private noncomputable def point (i : Fin 2) : Simplex 2 := by
  refine ⟨EuclideanSpace.single i 1, fun j ↦ ?_, ?_⟩
  · simp only [EuclideanSpace.single, PiLp.single_apply]
    split <;> simp
  · simp only [EuclideanSpace.single, PiLp.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

-- Agents meet their own type at rate one and become type zero. Only type one can switch
-- without a meeting, at rate two. The negative diagonal of η must not contribute.
private noncomputable def market : Population.Data 2 where
  size := le_rfl
  init := point 0
  η i j := if i = j then -1 else if i = 0 then 0 else 2
  nonneg i j h := by simp [h]; split <;> norm_num
  θ i j _ := if i = j then 1 else 0
  pos i j _ := by split <;> simp
  cont _ _ := continuous_const
  balance i j p := by
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h]
  lip i j := by
    by_cases h : i = j
    · simp only [h, ite_true, mul_one]
      refine ⟨1, fun p q ↦ ?_⟩
      simpa [Subtype.edist_eq] using PiLp.edist_apply_le p.val q.val j
    · simp only [ite_eq_right h, mul_zero]
      exact ⟨0, LipschitzWith.const 0⟩
  ν _ _ := point 0

example : generator market (point 0) 1 0 = 3 ∧ generator market (point 0) 1 1 = -3 := by
  norm_num [generator, market, point, EuclideanSpace.single, Finset.univ_fin2, Fin.sum_univ_two]

-- The path jumps at zero when extended to the left. Its right derivative is zero.
example : solution market (fun t ↦ if 0 ≤ t then point 0 else point 1) := by
  have hz (j : Fin 2) : ∑ i, (point 0).val i * generator market (point 0) i j = 0 := by
    fin_cases j <;>
      norm_num [generator, market, point, EuclideanSpace.single, Finset.univ_fin2, Fin.sum_univ_two]
  apply (rules market (point 0) _).2.2.2.2.1.mpr
  refine ⟨ite_eq_left le_rfl, ?_⟩
  intro t ht j
  rw [ite_eq_left ht, hz]
  refine (hasDerivWithinAt_const t (Ici 0) ((point 0).val j)).congr_of_mem ?_ ht
  intro s hs
  rw [ite_eq_left (mem_Ici.mp hs)]
