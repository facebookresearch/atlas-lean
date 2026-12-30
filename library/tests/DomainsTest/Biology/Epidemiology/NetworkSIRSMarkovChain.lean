/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.NetworkSIRSMarkovChain
import Mathlib.Tactic

namespace DomainsTest.Biology.Epidemiology.NetworkSIRSMarkovChain

open Domains.Biology.Epidemiology.NetworkSIRSMarkovChain ProbabilityTheory

-- With positive rates, the rate matrix of the complete graph on two vertices is a rate matrix.
example : IsRateMatrix (sirsRateMatrix (⊤ : SimpleGraph (Fin 2)) 1 2 3 4) :=
  isRateMatrix_sirsRateMatrix _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- On one vertex, the infected configuration moves to the recovered one at the recovery rate.
example (G : SimpleGraph (Fin 1)) (β δ γ σ : ℝ) :
    sirsJumpRate G β δ γ σ (fun _ => 1) (fun _ => 2) = δ := by
  have h : (fun _ : Fin 1 => (2 : Fin 3)) = Function.update (fun _ => 1) 0 2 := by
    funext i
    fin_cases i
    rfl
  simp [sirsJumpRate_eq, h]

-- On two adjacent vertices, the susceptible vertex next to the infected one is infected at rate
-- `β` times its one infected neighbour.
example (β δ γ σ : ℝ) :
    sirsJumpRate (⊤ : SimpleGraph (Fin 2)) β δ γ σ ![0, 1] ![1, 1] = β := by
  have h₁ : (![1, 1] : Fin 2 → Fin 3) = Function.update ![0, 1] 0 1 := by
    funext j
    fin_cases j <;> rfl
  have h₂ : Function.update (![0, 1] : Fin 2 → Fin 3) 0 1 ≠ Function.update ![0, 1] 0 2 :=
    fun h => by simpa using congrFun h 0
  have h₃ : Function.update (![0, 1] : Fin 2 → Fin 3) 0 1 ≠ Function.update ![0, 1] 1 2 :=
    fun h => by simpa using congrFun h 1
  have hc : ({x | ¬0 = x ∧ (![0, 1] : Fin 2 → Fin 3) x = 1} : Finset (Fin 2)).card = 1 := by
    decide
  simp [sirsJumpRate_eq, Fin.sum_univ_two, h₁, h₂, h₃, hc]

-- No configuration without infected vertices moves to one with an infected vertex.
example (G : SimpleGraph (Fin 2)) (β δ γ σ : ℝ) :
    sirsRateMatrix G β δ γ σ ![0, 2] ![1, 2] = 0 :=
  sirsRateMatrix_eq_zero_of_infectionFree G β δ γ σ (by decide) ⟨0, rfl⟩

end DomainsTest.Biology.Epidemiology.NetworkSIRSMarkovChain
