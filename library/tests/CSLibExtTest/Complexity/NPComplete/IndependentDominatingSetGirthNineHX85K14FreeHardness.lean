/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14FreeHardness
import CSLibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14FreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-! # Tests of the reduction from SAT to INDEPENDENT DOMINATING SET on gc_529 -/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14Free

open Cslib.CookLevin

/-- With membership in NP, the reduction makes INDEPENDENT DOMINATING SET on gc_529 NP-complete. -/
example : Cslib.Complexity.NPComplete independentDominatingSetGirthNineHX85K14FreeDec :=
  .mk independentDominatingSetGirthNineHX85K14Free_mem_NP <|
    .of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_independentDominatingSetGirthNineHX85K14Free

/-- The reduction rejects the image of the empty bit string, which encodes no formula, accepts the
images of the codes of the empty conjunction and of `x₀`, and rejects that of `x₀ ∧ ¬x₀`. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    [[], encodeCNF [], encodeCNF [[(0, true)]], encodeCNF [[(0, true)], [(0, false)]]].map
      (independentDominatingSetGirthNineHX85K14FreeDec ∘ f) = [false, true, true, false] := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_independentDominatingSetGirthNineHX85K14Free
  have h₀ : [] ∉ SATLang := fun ⟨φ, he, _⟩ => by
    have hl := encodeCNF_length φ
    simp only [he, List.length_nil] at hl
    omega
  have h₁ : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  have h₂ : encodeCNF [[(0, true)]] ∈ SATLang := ⟨_, rfl, fun _ => true, by simp⟩
  have h₃ : encodeCNF [[(0, true)], [(0, false)]] ∉ SATLang := fun ⟨φ, he, v, hv⟩ => by
    cases encodeCNF_injective he
    simp at hv
  exact ⟨f, hf, by simp [← h, satDec, h₀, h₁, h₂, h₃]⟩

-- The formula `x₀`: the cycle `0, …, 8` of the variable, the path `9, …, 20` of the clause with its
-- root `27`, the wire `21, 22, 23` of the literal, the unattached path `24, 25, 26`, and the
-- separate path `28, 29, 30`.
example : inst (shapeOf [true, false, true, false, true, false]) =
    (31, [(0, 1), (0, 8), (0, 23), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (9, 10),
      (9, 27), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (14, 21), (15, 16), (16, 17),
      (17, 18), (18, 19), (19, 20), (21, 22), (22, 23), (24, 25), (25, 26), (28, 29), (29, 30)],
      10) := by
  decide +kernel

-- The formula `x₀ ∧ ¬x₀`: the cycle of the variable runs through both rows, and the wire of the
-- second clause is the negative one.
example : let s := shapeOf [true, false, true, true, false, true, false, false, true]
    link s (.grid 0 0 8) (.grid 0 1 0) ∧ link s (.grid 0 1 8) (.grid 0 0 0) ∧
      link s (.grid 0 1 17) (.grid 0 1 24) ∧ link s (.grid 0 1 5) (.grid 0 1 26) ∧
      ¬ link s (.grid 0 1 14) (.grid 0 1 21) := by
  decide

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14Free
