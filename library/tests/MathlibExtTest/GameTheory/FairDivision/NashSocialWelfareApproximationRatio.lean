/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.NashSocialWelfareApproximationRatio
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.FairDivision.Indivisible

-- Giving both goods to the first agent cannot attain any finite approximation factor:
-- when both agents value each good at one, a split has positive welfare and this output has zero.
example (ρ : ℝ) : ¬ (nashSocialWelfareApproximationRatio (Fin 2) (Fin 2)).1.1
    (fun _ _ => 0) ρ := by
  intro h
  obtain ⟨_, hbound⟩ := h
  have hsplit := hbound (fun _ _ => 1) (fun _ _ => zero_le_one) id
  norm_num [nashSocialWelfare, nashWelfare, value, bundleValue, bundle, Finset.filter_eq',
    Fin.prod_univ_succ, Fin.sum_univ_succ] at hsplit

-- For one agent the only complete allocation is optimal, including for bundle valuations
-- where the empty bundle need not have value zero.
example {γ : Type*} [Fintype γ] :
    (nashSocialWelfareApproximationRatio Unit γ).1.2 (fun _ _ => ()) 1 := by
  refine ⟨le_rfl, fun v _ _ Y => ?_⟩
  rw [Subsingleton.elim Y (fun _ => ()), one_mul]
