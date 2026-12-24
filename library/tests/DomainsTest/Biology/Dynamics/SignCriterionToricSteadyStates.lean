/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SignCriterionToricSteadyStates
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the sign criterion for toric steady states -/

namespace DomainsTest.Biology.Dynamics.SignCriterionToricSteadyStates

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.ToricSteadyStatesWanted
open WantedExt.Biology.SignCriterionToricSteadyStatesWanted

-- Two parallel self-loops at the first species have positive flux but zero displacement.
private def y (_ : Fin 1) : Fin 2 → ℕ := ![1, 0]

private def loops : ReactionNetwork (Fin 2) (Fin 2) := ⟨fun _ => y 0, fun _ => y 0⟩

private def Z : Matrix (Fin 2) (Fin 1) ℤ := fun i _ => ![0, 1] i

example : complexPairRates loops y (![2, 3] : Fin 2 → ℝ) 0 0 = 5 := by
  norm_num [complexPairRates, loops, Fin.sum_univ_two]

private theorem loops_partition (k : Fin 2 → ℝ) :
    ∃ b : Module.Basis (Fin 1) ℝ (LinearMap.ker (sigmaMap y (complexPairRates loops y k))),
      Condition31 y (complexPairRates loops y k) b id := by
  have ht : LinearMap.ker (sigmaMap y (complexPairRates loops y k)) = ⊤ := by
    apply LinearMap.ker_eq_top.mpr
    ext x i
    simp [sigmaMap_apply, y]
  let b := (Pi.basisFun ℝ (Fin 1)).map (LinearEquiv.ofTop _ ht).symm
  refine ⟨b, fun i c => ?_⟩
  rw [Subsingleton.elim c i]
  simp [b, Pi.basisFun_apply]

private theorem loops_sign_criterion {α σ : Fin 2 → ℝ}
    (hs : IsSignWitness (1 : Matrix (Fin 2) (Fin 2) ℤ) Z α σ)
    (a v : Fin 2 → ℝ) (ha : ∀ i, α i = 0 → 0 < a i) (hv : ∀ j, 0 < v j) :
    let x := firstState α σ a
    IsMultistationarityWitness loops Z (fun j => v j / x 0) x (fun i => x i * Real.exp (α i)) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := 1
  have hA : LinearIndependent ℝ fun j i => (A j i : ℝ) := by
    convert (Pi.basisFun ℝ (Fin 2)).linearIndependent using 1
    funext j i
    simp [A, Matrix.one_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  have hker (v : Fin 2 → ℝ) : (∀ j, ∑ i, (A j i : ℝ) * v i = 0) ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', id c = id c' ∧ u = fun i => (y c' i : ℝ) - y c i} := by
    have he : {u | ∃ c c', id c = id c' ∧ u = fun i => (y c' i : ℝ) - y c i} =
        ({0} : Set (Fin 2 → ℝ)) := by ext; simp [y, funext_iff]
    rw [he]
    simp [A, Matrix.one_apply, ite_mul, funext_iff]
  have hcone (f : Fin 2 → ℝ) :
      f ∈ WantedExt.Biology.ElementaryModesWanted.fluxCone (stoichiometricMatrix loops) Set.univ ↔
        ∀ j, 0 ≤ f j := by
    change ((stoichiometricMatrix loops).mulVec f = 0 ∧ _) ↔ _
    have hz : stoichiometricMatrix loops = 0 := by ext; simp [stoichiometricMatrix, loops]
    simp [hz]
  have hy : Set.range y = loops.complexes := by simp [loops, ReactionNetwork.complexes, y]
  have crit := exists_multistationarity_iff_sign_witness loops y
    (Function.injective_of_subsingleton _) hy id (fun k _ => loops_partition k)
    A hA hker Z (by decide)
    (fun _ => ⟨fun _ => 1, (hcone _).mpr fun _ => zero_le_one, one_ne_zero⟩)
  have hw := (crit.2 2 1 (fun f => by simp [hcone f])).2.1 α σ hs a ha v (fun j => (hv j).le)
    (by simpa using hv)
  simpa [loops, y, Fin.prod_univ_two] using hw.1

-- A negative log change halves the first concentration; the zero log change leaves the
-- second at seven. The auxiliary value -5 at the changing coordinate is immaterial.
example : IsMultistationarityWitness loops Z ![2, 3] ![4, 7] ![2, 7] := by
  let α : Fin 2 → ℝ := ![Real.log (1 / 2), 0]
  let σ : Fin 2 → ℝ := ![-2, 0]
  let a : Fin 2 → ℝ := ![-5, 7]
  have hn : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hs : IsSignWitness (1 : Matrix (Fin 2) (Fin 2) ℤ) Z α σ := by
    refine ⟨fun h => hn.ne (congrFun h 0), fun h => (by norm_num : (-2 : ℝ) ≠ 0) (congrFun h 0),
      ⟨α, ?_⟩, ?_, fun i => ?_⟩
    · funext j
      change (∑ i, ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) * α i) = α j
      simp [Matrix.one_apply, ite_mul]
    · rw [LinearMap.mem_ker]
      funext j
      change (∑ i, (Z i j : ℝ) * σ i) = 0
      norm_num [Fin.sum_univ_two, Z, σ]
    · fin_cases i <;> norm_num [α, σ, sign_neg hn]
  have h₁ : firstState α σ a = ![4, 7] := by
    funext i
    fin_cases i <;> norm_num [firstState, α, σ, a, hn.ne, Real.exp_log (by norm_num : 0 < (1:ℝ)/2)]
  have hw := loops_sign_criterion hs a ![8, 12]
    (by intro i; fin_cases i <;> norm_num [α, a, hn.ne])
    (by intro j; fin_cases j <;> norm_num)
  rw [h₁] at hw
  convert hw using 1
  · funext j
    fin_cases j <;> norm_num
  · funext i
    fin_cases i <;> norm_num [α, Real.exp_log (by norm_num : 0 < (1:ℝ)/2)]

-- Both states are steady at any rates, but a change in the second coordinate violates Z.
example (k : Fin 2 → ℝ) : ¬ IsMultistationarityWitness loops Z k ![4, 7] ![2, 6] := by
  rintro ⟨_, _, _, _, _, _, hz⟩
  have h := congrFun (LinearMap.mem_ker.mp hz) 0
  change (∑ i, (Z i 0 : ℝ) * ((![4, 7] : Fin 2 → ℝ) i - ![2, 6] i)) = 0 at h
  norm_num [Fin.sum_univ_two, Z] at h

end DomainsTest.Biology.Dynamics.SignCriterionToricSteadyStates
