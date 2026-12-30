/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.StageStructuredMosquito
import Mathlib.Tactic.NormNum

/-!
# Tests for the stage-structured mosquito model
-/

namespace DomainsTest.Biology.Epidemiology.StageStructuredMosquito

open MeasureTheory ProbabilityTheory
open Domains.Biology.Epidemiology.StageStructuredMosquito

-- Illustrative parameters: 20 eggs per female per day, stage durations of 4, 3 and 1 days, pupal
-- and adult death rates 1/4 and 1/10, larval low-density death rates 1/20 and 1/30, carrying
-- capacity 1000 and relative density dependence 10 on late instars.
noncomputable def site : Parameters :=
  ⟨20, 4, 3, 1, 1 / 4, 1 / 10, 1 / 20, 1 / 30, 1000, 10, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- With 100 adult females and no other stage, eggs appear at 20 eggs per female per day.
example : field site ![0, 0, 0, 100] 0 = 2000 := by
  norm_num [field, site]

-- Pupae emerge at the rate `P / d_P`, half of them female, while adults die at the rate `μ_M M`.
example : field site ![0, 0, 10, 2] 3 = 4.8 := by
  norm_num [field, site]

-- The zero state is an equilibrium.
example : field site 0 = 0 :=
  (stage_structured_mosquito_model.{0} site).1.2

-- A solution that starts in the closed orthant stays there.
example (x : ℝ → Fin 4 → ℝ) (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (field site (x t)) t)
    (h₀ : ∀ i, 0 ≤ x 0 i) (t : ℝ) (ht : 0 ≤ t) (i : Fin 4) : 0 ≤ x t i :=
  (stage_structured_mosquito_model.{0} site).1.1 _ (convex_Ici 0) x hx 0
    (Set.mem_Ici.2 le_rfl) h₀ t ht ht i

-- A pupa of mean duration one day, dying at rate 1/4, emerges with probability 4/5.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (D T : Ω → ℝ)
    (hD : HasLaw D (expMeasure site.dP⁻¹) P) (hT : HasLaw T (expMeasure site.μP) P)
    (hDT : IndepFun D T P) : P.real {ω | D ω < T ω} = 4 / 5 := by
  rw [((stage_structured_mosquito_model site).2.1.1 P).2.2 D T hD hT hDT]
  norm_num [site]

-- Early-instar survival is lower at the carrying capacity than at low density.
example : 1 / (1 + site.dE * (site.μE0 * (1 + 1000 / site.K))) <
    1 / (1 + site.dE * (site.μE0 * (1 + 0 / site.K))) :=
  (stage_structured_mosquito_model.{0} site).2.1.2.1 (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 (by norm_num)) (by norm_num)

-- Three independent exponential stage durations do not add up to an exponential duration.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Fin 3 → Ω → ℝ) (hind : iIndepFun T P)
    (hT : ∀ i, HasLaw (T i) (expMeasure (i + 1 : ℝ)) P) :
    ¬ HasLaw (fun ω => T 0 ω + T 1 ω + T 2 ω) (expMeasure 2) P :=
  ((stage_structured_mosquito_model site).2.2 P T (fun i => (i : ℝ) + 1)
    (fun i => by positivity) hind hT).1 2 (by norm_num)

-- With the pairwise distinct rates 1, 2 and 3, the sum has the hypoexponential law.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Fin 3 → Ω → ℝ) (hind : iIndepFun T P)
    (hT : ∀ i, HasLaw (T i) (expMeasure (i + 1 : ℝ)) P) :
    HasLaw (fun ω => T 0 ω + T 1 ω + T 2 ω)
      (hypoexpMeasure (fun k => if h : k < 3 then (((⟨k, h⟩ : Fin 3) : ℕ) : ℝ) + 1 else 0) 3) P :=
  ((stage_structured_mosquito_model site).2.2 P T (fun i => (i : ℝ) + 1)
    (fun i => by positivity) hind hT).2 (fun i j h => Fin.ext (by simpa using h))

end DomainsTest.Biology.Epidemiology.StageStructuredMosquito
