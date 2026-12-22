/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TernaryAgreementInformationGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open InformationTheory
open scoped BigOperators ENNReal

private noncomputable def weight (z : Fin 3 × Fin 3) : ℝ := if z.1 = z.2 then 1 / 6 else 1 / 12

private theorem weight_nn (z) : 0 ≤ weight z := by unfold weight; split <;> norm_num

private noncomputable def optimizer : PMF (Fin 3 × Fin 3) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (weight z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => weight_nn z)]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, weight])

private theorem atom (i j : Fin 3) :
    (optimizer (i,j)).toReal = if i = j then (1 / 6 : ℝ) else 1 / 12 := by
  exact ENNReal.toReal_ofReal (weight_nn (i,j))

-- The claimed minimizing table actually satisfies BOTH constraints and attains the bound.
example : finiteMutualInformation optimizer = Real.logb 2 3 - 3 / 2 := by
  have hy : optimizer.map Prod.snd = PMF.uniformFintype (Fin 3) := by
    apply PMF.ext
    intro j
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [PMF.toReal_map_snd_apply, Fin.sum_univ_three, atom, atom, atom]
    fin_cases j <;> norm_num [PMF.uniformFintype_apply]
  have hd : (∑ i : Fin 3, (optimizer (i,i)).toReal) = 1 / 2 := by
    simp only [atom, ite_true]
    norm_num [Fin.sum_univ_three]
  obtain ⟨_, _, _, _, he⟩ := ternary_agreement_information_gap optimizer hy hd
  exact he.mpr atom

-- Under the same two constraints, even one missing off-diagonal atom forces
-- STRICTLY more information, not merely the weak Fano lower bound.
example (p : PMF (Fin 3 × Fin 3))
    (hy : p.map Prod.snd = PMF.uniformFintype (Fin 3))
    (hd : (∑ i : Fin 3, (p (i,i)).toReal) = 1 / 2)
    (hz : p (0,1) = 0) :
    Real.logb 2 3 - 3 / 2 < finiteMutualInformation p := by
  obtain ⟨_, _, hlo, _, he⟩ := ternary_agreement_information_gap p hy hd
  apply lt_of_le_of_ne hlo
  intro h
  have h01 := he.mp h.symm 0 1
  norm_num [hz] at h01
