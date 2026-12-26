/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.OneSidedUnsustainability

/-!
# Boundary cases for the one-sided unsustainability tests

The sign test includes equality at the initial date. Constant utility can attain
the sustainable floor, and a zero real interest rate precludes inferring the
sign of net investment from the growth identity alone.
-/

open Set MathlibExt.Economics.OneSidedUnsustainability

namespace DomainsTest.Economics.OneSidedUnsustainability

private noncomputable def zeroPath : EconomicPath 1 1 := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

-- At time zero, zero growth satisfies the weak test with positive real interest.
example (U : (Fin 1 → ℝ) → ℝ) :
    hamiltonian U zeroPath (fun _ => 0) 0 ≤ U (zeroPath.consumption 0) := by
  refine hamiltonian_le_utility_of_nonpositive
    (Q := fun _ => 0) (p := 1) (r := 1) (y := 0) zero_lt_one ?_ zero_lt_one ?_ (Or.inr le_rfl)
  · intro j
    simp
  · simp [netInvestment]

private def freeProduction (_ : Fin 1 → ℝ) : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := univ

-- Constant zero utility attains its greatest floor with zero investment.
-- The strict conclusion requires the nonconstancy hypothesis.
example :
    IsGreatest (sustainableFloors freeProduction (fun _ => 0) 1 0 (zeroPath.stocks 0)) 0 ∧
    welfare (fun _ => 0) 1 0 zeroPath = 0 ∧
    netInvestment zeroPath (fun _ => 0) 0 = 0 := by
  have hf : Feasible freeProduction (fun _ => 0) 1 0 (zeroPath.stocks 0) zeroPath := by
    refine ⟨rfl, continuousOn_const, ?_, ?_⟩
    · simp
    · intro s _
      exact ⟨(hasDerivAt_const s (0 : Fin 1 → ℝ)).hasDerivWithinAt, mem_univ _⟩
  refine ⟨⟨⟨zeroPath, hf, fun _ _ => le_rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro u ⟨y, _, hu⟩
    exact hu 0 self_mem_Ici
  · simp [welfare]
  · simp [netInvestment]

-- This checks only the sign inference from Y' = R · QI. At R = 0 the product
-- vanishes even for unit investment in a stock with unit price.
example :
    let x : EconomicPath 1 1 := ⟨fun _ => 0, fun _ => 1, fun s _ => s⟩
    let z := netInvestment x (fun _ => 1) 0
    0 * z = 0 ∧ 0 < z := by
  simp [netInvestment, dotProduct]

end DomainsTest.Economics.OneSidedUnsustainability
