/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLatenessTwoMachineUnitNoWaitJobShopReleaseLatenessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness

open MetaMathlibExt.ComplexityTheory (IsPolyTime)

/-- The problem has polynomial-time verifiers with polynomially bounded certificates. -/
example : twoMachineUnitNoWaitJobShopReleaseLatenessDec ∈ Cslib.Complexity.NP :=
  twoMachineUnitNoWaitJobShopReleaseLateness_mem_NP

/-- Unfolded: a polynomial certificate bound and a polynomial-time verifier exist. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ x, twoMachineUnitNoWaitJobShopReleaseLatenessDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true :=
  twoMachineUnitNoWaitJobShopReleaseLateness_mem_NP

/-- A concrete no-instance: two one-operation jobs on machine `1`, both due at `1` with
`K = 0`, would both have to start at time `0` on the same machine. -/
example : ¬ TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible
    ([(1, 1, 0, (1, 0)), (1, 1, 0, (1, 0))], (0, 0)) := by
  rintro ⟨σ, hdis, -, -, hlate⟩
  let o₀ : Operation ([(1, 1, 0, (1, 0)), (1, 1, 0, (1, 0))], (0, 0)) := ⟨0, ⟨0, by decide⟩⟩
  let o₁ : Operation ([(1, 1, 0, (1, 0)), (1, 1, 0, (1, 0))], (0, 0)) := ⟨1, ⟨0, by decide⟩⟩
  have h₀ := hlate 0 ⟨0, by decide⟩ rfl
  have h₁ := hlate 1 ⟨0, by decide⟩ rfl
  have hne : o₀ ≠ o₁ := fun e => absurd (congrArg (fun o => o.1.val) e) (by decide)
  have hs := hdis o₀ o₁ hne rfl
  simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
    List.getElem_cons_succ] at h₀ h₁
  change σ o₀ + 1 ≤ σ o₁ ∨ σ o₁ + 1 ≤ σ o₀ at hs
  change ((σ o₀ + 1 : ℕ) : ℤ) - ((1 : ℤ) - 0) ≤ (0 : ℤ) - 0 at h₀
  change ((σ o₁ + 1 : ℕ) : ℤ) - ((1 : ℤ) - 0) ≤ (0 : ℤ) - 0 at h₁
  omega

/-- A concrete yes-instance: a job of two operations starting on machine `1` at its release
date `1`, finishing at `3` against due date `3`, meets the bound `K = 0`. -/
example : TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible ([(1, 2, 1, (3, 0))], (0, 0)) := by
  refine ⟨fun o => 1 + o.2.1, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hne -
    obtain ⟨j, hj⟩ := j
    obtain ⟨j', hj'⟩ := j'
    obtain rfl : j = 0 := by simpa using hj
    obtain rfl : j' = 0 := by simpa using hj'
    have hv : k.val ≠ k'.val := fun e => hne (congrArg (Sigma.mk _) (Fin.ext e))
    dsimp only
    omega
  · intro j k k' hk
    dsimp only
    omega
  · intro j k hk
    obtain ⟨j, hj⟩ := j
    obtain rfl : j = 0 := by simpa using hj
    simp [hk]
  · intro j k hk
    obtain ⟨j, hj⟩ := j
    obtain rfl : j = 0 := by simpa using hj
    have hk' : k.val = 1 := by simpa using hk
    simp [hk']

/-- The concrete instance is well formed. -/
example : WellFormed ([(1, 2, 1, (3, 0))], (0, 0)) := by
  simp [WellFormed]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness
