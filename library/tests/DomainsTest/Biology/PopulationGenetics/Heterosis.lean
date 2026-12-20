/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Heterosis
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics
open MathlibExt.Biology.PopulationGenetics.Selection

-- With additive viabilities, even independent draws from a variable frequency distribution
-- give exactly the same mean as drawing both gametes from a single population.
example (P : Measure ℝ) [IsProbabilityMeasure P] (hP : ∀ᵐ q ∂P, q ∈ Set.Icc (0 : ℝ) 1) :
    let p := fun q : ℝ => ![1 - q, q]
    let w : Fin 2 → Fin 2 → ℝ := ![![1, 1 / 2], ![1 / 2, 0]]
    (∫ q, ∑ i, ∑ j, p q.1 i * p q.2 j * w i j ∂P.prod P) =
      ∫ q, diploidMeanFitness (p q) w ∂P := by
  have h₁ : IdentDistrib id Prod.fst P (P.prod P) :=
    ⟨measurable_id.aemeasurable, measurable_fst.aemeasurable, by simp⟩
  have h₂ : IdentDistrib id Prod.snd P (P.prod P) :=
    ⟨measurable_id.aemeasurable, measurable_snd.aemeasurable, by simp⟩
  have hi : IndepFun Prod.fst Prod.snd (P.prod P) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have H := heterosis_eq_variance (s := 1) (h := 1 / 2) hP h₁ h₂ hi
    (by norm_num) (by norm_num)
  have hz := (H.2 zero_lt_one).2.1 (Or.inl rfl)
  simpa only [mul_one, sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    sub_eq_zero.mp hz
