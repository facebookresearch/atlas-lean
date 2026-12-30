/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.SpecificFluxEnzymeCost
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Boundary and optimization tests for specific flux -/

open MetabolicNetwork.SpecificFlux
open scoped Matrix

noncomputable section

namespace SpecificFluxTest

private def V : Fin 2 → ℝ := ![1, -1]

private def rates : Bool → Fin 2 → ℝ
  | true => ![2, -2]
  | false => ![1, -1]

-- The reverse reaction has negative flux and negative rate, not negative demand.
-- Both states are admissible, but only the first minimizes cost at unit output.
example : IsGreatest (specificFluxes (ℝ ∙ V) 0 rates 3) 1 := by
  apply (isGreatest_on_fluxLine_iff (V := V) (by norm_num [V]) (by norm_num) one_pos).2
  constructor
  · refine ⟨true, ?_, ?_⟩
    · intro j _
      fin_cases j <;> norm_num [V, rates]
    · norm_num [enzymeCost, Fin.sum_univ_two, V, rates]
  · rintro _ ⟨x, _, rfl⟩
    cases x <;> norm_num [enzymeCost, Fin.sum_univ_two, V, rates]

-- An idle reaction at zero rate may waste enzyme in the unreduced problem.
-- The same expenditure cannot occur in the reduced problem.
example : let k : Unit → Fin 2 → ℝ := fun _ => ![1, 0]
    (4 : ℝ) ∈ unitEnzymeCosts ⊤ 0 k ∧ (4 : ℝ) ∉ reducedCosts ⊤ 0 k := by
  dsimp only
  constructor
  · refine ⟨(), ![1, 3], ?_, Submodule.mem_top, ?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num
    · norm_num [Pi.mul_apply]
    · norm_num [Fin.sum_univ_two]
  · rintro ⟨_, v, _, hr, _, hcost⟩
    norm_num [enzymeCost, Fin.sum_univ_two, hr] at hcost

-- Totalized division alone would assign zero cost here despite the nonzero flux.
example : ¬ Compatible (![1, 0] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) := by
  intro h
  exact (h 1 (by norm_num)).1 (by norm_num)

-- Two parallel unit-rate branches feed a common output. Each pure branch is elementary;
-- their equal mixture has the same optimum cost but contains a proper steady-state support.
private def branches : Matrix (Fin 1) (Fin 3) ℝ := !![1, 1, -1]

private def mixed : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]

open WantedExt.Biology.ElementaryModesWanted

example : let f : Unit → Fin 3 → ℝ := fun _ _ => 1
    IsLeast (reducedCosts (LinearMap.ker branches.mulVecLin) 2 f) (enzymeCost (f ()) mixed) ∧
      ¬ IsElementaryMode (fluxCone branches ∅) mixed := by
  dsimp only
  constructor
  · constructor
    · refine ⟨(), mixed, ?_, by norm_num [mixed], ?_, rfl⟩
      · change branches *ᵥ mixed = 0
        ext i
        fin_cases i
        norm_num [branches, mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · intro i _
        fin_cases i <;> norm_num [mixed]
    · rintro _ ⟨_, v, hv, hr, _, rfl⟩
      change branches *ᵥ v = 0 at hv
      have h := congrFun hv 0
      simp [branches, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr] at h
      norm_num [enzymeCost, Fin.sum_univ_three, mixed, hr]
      linarith
  · intro hm
    let w : Fin 3 → ℝ := ![1, 0, 1]
    apply hm.2.2 w
    · refine ⟨?_, by simp⟩
      ext i
      fin_cases i
      norm_num [branches, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · intro hz
      have h := congrFun hz 0
      norm_num [w] at h
    · constructor
      · intro j _
        fin_cases j <;> norm_num [Function.mem_support, mixed]
      · intro h
        exact (h (show (1 : Fin 3) ∈ Function.support mixed by norm_num [mixed, Function.mem_support]))
          (by norm_num [w])

-- The specific flux is a quotient by invested enzyme: even output zero cannot be achieved
-- at a zero budget merely because real division in Lean is total.
example {R X : Type*} [Fintype R] (K : Submodule ℝ (R → ℝ)) (r : R) (f : X → R → ℝ) :
    specificFluxes K r f 0 = ∅ := by
  ext q
  simp [specificFluxes]

end SpecificFluxTest
