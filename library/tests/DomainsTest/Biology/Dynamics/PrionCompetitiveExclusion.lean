/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PrionCompetitiveExclusion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for competitive exclusion

Two distinct strains give a critical disease-free case and an endemic case in which
both single-strain equilibria exist. The forward-solution test starts on the boundary.
-/

namespace DomainsTest.Biology.Dynamics.PrionCompetitiveExclusion

open WantedExt.Biology.PrionCompetitiveExclusionWanted
open Filter Set
open scoped Topology

private noncomputable def twoStrains (lambda₀ : ℝ) : Params 1 where
  lambda := lambda₀
  gamma := 1
  tau i := if i = 0 then 2 else 1
  beta _ := 1
  mu _ := 1
  x _ := 1

private lemma positive_tau (lambda₀ : ℝ) (i : Fin 2) : 0 < (twoStrains lambda₀).tau i := by
  fin_cases i <;> norm_num [twoStrains]

local notation "exclusion" h:arg =>
  competitive_exclusion 1 (twoStrains _) h one_pos (positive_tau _)
    (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos)

private lemma reproduction_zero (lambda₀ : ℝ) :
    reproductionNumber (twoStrains lambda₀) 0 = lambda₀ / 2 := by
  norm_num [twoStrains, reproductionNumber]
  ring

private lemma reproduction_one (lambda₀ : ℝ) :
    reproductionNumber (twoStrains lambda₀) 1 = lambda₀ / 4 := by
  norm_num [twoStrains, reproductionNumber]

private lemma reproduction_injective {lambda₀ : ℝ} (h : 0 < lambda₀) :
    Function.Injective (reproductionNumber (twoStrains lambda₀)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · change reproductionNumber (twoStrains lambda₀) 0 =
      reproductionNumber (twoStrains lambda₀) 1 at hij
    rw [reproduction_zero, reproduction_one] at hij
    linarith
  · change reproductionNumber (twoStrains lambda₀) 1 =
      reproductionNumber (twoStrains lambda₀) 0 at hij
    rw [reproduction_zero, reproduction_one] at hij
    linarith
  · rfl

private lemma reproduction_max {lambda₀ : ℝ} (h : 0 < lambda₀) :
    reproductionNumber (twoStrains lambda₀) 0 = R0 (twoStrains lambda₀) := by
  apply le_antisymm (Finset.le_sup' _ (Finset.mem_univ _))
  refine Finset.sup'_le _ _ fun i _ => ?_
  fin_cases i
  · rfl
  · change reproductionNumber (twoStrains lambda₀) 1 ≤ reproductionNumber (twoStrains lambda₀) 0
    rw [reproduction_one, reproduction_zero]
    linarith

private noncomputable def initial : State 1 := (0, fun _ => 1, 0)

example :
    ∃ z : ℝ → State 1, z 0 = initial ∧
      IsIntegralCurveOn z (fun _ => field (twoStrains 6)) (Ici 0) ∧
      (∀ t ≥ 0, z t ∈ stateSpace 1) ∧
      ∀ y : ℝ → State 1, IsIntegralCurveOn y (fun _ => field (twoStrains 6)) (Ici 0) →
        y 0 = initial → EqOn y z (Ici 0) := by
  exact (exclusion (show (0 : ℝ) < 6 by norm_num)).1 initial
    ⟨le_rfl, fun _ => ⟨zero_le_one, le_rfl⟩⟩

example : IsGloballyAsymptoticallyStable (twoStrains 2) (stateSpace 1)
    (diseaseFree (twoStrains 2)) := by
  have h : (0 : ℝ) < 2 := by norm_num
  apply ((exclusion h).2 (reproduction_injective h)).1
  rw [← reproduction_max h, reproduction_zero]
  norm_num

example : ∀ i : Fin 2, endemic (twoStrains 6) i ∈ stateSpace 1 ∧
    field (twoStrains 6) (endemic (twoStrains 6) i) = 0 ∧
    0 < (endemic (twoStrains 6) i).1 ∧ 0 < (endemic (twoStrains 6) i).2.1 i ∧
    0 < mass (twoStrains 6) (endemic (twoStrains 6) i) i := by
  have h : (0 : ℝ) < 6 := by norm_num
  intro i
  apply ((exclusion h).2 (reproduction_injective h)).2.1 i
  fin_cases i
  · change 1 < reproductionNumber (twoStrains 6) 0
    norm_num [reproduction_zero]
  · change 1 < reproductionNumber (twoStrains 6) 1
    norm_num [reproduction_one]

example (z : ℝ → State 1) (hz : IsIntegralCurveOn z (fun _ => field (twoStrains 6)) (Ici 0))
    (h₀ : z 0 = initial) : Tendsto z atTop (𝓝 (endemic (twoStrains 6) 0)) := by
  have h : (0 : ℝ) < 6 := by norm_num
  have hmax := reproduction_max h
  have hR : 1 < R0 (twoStrains 6) := by rw [← hmax, reproduction_zero]; norm_num
  apply ((((exclusion h).2 (reproduction_injective h)).2.2 hR hmax).1).2.2.2 z hz
  rw [h₀]
  exact ⟨⟨le_rfl, fun _ => ⟨zero_le_one, le_rfl⟩⟩, one_pos, by
    norm_num [mass, initial, twoStrains]⟩

example : IsGloballyAsymptoticallyStable (twoStrains 6)
    {z ∈ stateSpace 1 | 0 < z.2.1 0 ∧ 0 < mass (twoStrains 6) z 0}
    (endemic (twoStrains 6) 0) := by
  have h : (0 : ℝ) < 6 := by norm_num
  have hmax := reproduction_max h
  have hR : 1 < R0 (twoStrains 6) := by rw [← hmax, reproduction_zero]; norm_num
  exact (((exclusion h).2 (reproduction_injective h)).2.2 hR hmax).1

example : ¬ IsLyapunovStable (twoStrains 6) (stateSpace 1) (endemic (twoStrains 6) 1) := by
  have h : (0 : ℝ) < 6 := by norm_num
  have hmax := reproduction_max h
  have hR : 1 < R0 (twoStrains 6) := by rw [← hmax, reproduction_zero]; norm_num
  have h₁ : 1 < reproductionNumber (twoStrains 6) 1 := by norm_num [reproduction_one]
  have claims := (exclusion h).2 (reproduction_injective h)
  obtain ⟨hmem, heq, _⟩ := claims.2.1 1 h₁
  intro hs
  have he := (claims.2.2 hR hmax).2 _ hmem heq hs
  have hv := congrArg Prod.fst he
  norm_num [endemic, twoStrains] at hv

end DomainsTest.Biology.Dynamics.PrionCompetitiveExclusion
