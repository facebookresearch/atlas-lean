/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.StrongBlackwellDominanceTypeSpaces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for strong Blackwell dominance in type spaces

`DomainsTest.Economics.StrongBlackwellDominanceTypeSpaces.stateLaw` reveals the state,
and `DomainsTest.Economics.StrongBlackwellDominanceTypeSpaces.typeLaw` reveals the second type.
`DomainsTest.Economics.StrongBlackwellDominanceTypeSpaces.uniformLaw` satisfies neither
support condition. All three laws have two states and two types in each component,
total mass one, and the strictly positive uniform state prior.

## Main results

* `DomainsTest.Economics.StrongBlackwellDominanceTypeSpaces.state_revelation`
  proves dominance for the state law and failure of the second-type support condition.
* `DomainsTest.Economics.StrongBlackwellDominanceTypeSpaces.type_refinement`
  proves dominance for the type law and failure of the state support condition.
* `DomainsTest.Economics.StrongBlackwellDominanceTypeSpaces.uniform_failure`
  derives non-dominance for the uniform law.

## References

* B. Brooks, A. Frankel and E. Kamenica, "Comparisons of signals",
  *American Economic Review* 114(9) (2024), 2981–3006,
  Section V, p. 2996; https://doi.org/10.1257/aer.20230430.
-/

namespace DomainsTest.Economics.StrongBlackwellDominanceTypeSpaces

open MathlibExt.Economics.StrongBlackwellDominanceTypeSpacesWanted

private noncomputable def stateLaw (ω t₁ _t₂ : Fin 2) : ℝ := if ω = t₁ then 1 / 4 else 0

private noncomputable def typeLaw (_ω t₁ t₂ : Fin 2) : ℝ := if t₂ = t₁ then 1 / 4 else 0

private noncomputable def uniformLaw (_ω _t₁ _t₂ : Fin 2) : ℝ := 1 / 8

private theorem state_revelation : StrongBlackwellDominates stateLaw ∧
    ∀ t₁, ¬{t₂ | 0 < ∑ ω, stateLaw ω t₁ t₂}.Subsingleton := by
  constructor
  · refine (strongBlackwellDominance_typeSpace_iff (Fin 2) (Fin 2) (Fin 2)
      (fun _ => 1 / 2) stateLaw ?_ ?_ ?_ ?_).2 ?_
    · intro ω t₁ t₂
      unfold stateLaw
      split <;> norm_num
    · norm_num [stateLaw, Fin.sum_univ_two]
    · intro ω
      fin_cases ω <;> norm_num [stateLaw, Fin.sum_univ_two]
    · intro ω
      norm_num
    · intro t₁
      left
      intro ω hω v hv
      have h₁ : ω = t₁ := by
        by_contra h
        simp [stateLaw, h] at hω
      have h₂ : v = t₁ := by
        by_contra h
        simp [stateLaw, h] at hv
      exact h₁.trans h₂.symm
  · intro t₁ h
    have h₀ : 0 < ∑ ω, stateLaw ω t₁ 0 := by
      fin_cases t₁ <;> norm_num [stateLaw, Fin.sum_univ_two]
    have h₁ : 0 < ∑ ω, stateLaw ω t₁ 1 := by
      fin_cases t₁ <;> norm_num [stateLaw, Fin.sum_univ_two]
    exact (by decide : (0 : Fin 2) ≠ 1) (h h₀ h₁)

private theorem type_refinement : StrongBlackwellDominates typeLaw ∧
    ∀ t₁, ¬{ω | 0 < ∑ t₂, typeLaw ω t₁ t₂}.Subsingleton := by
  constructor
  · refine (strongBlackwellDominance_typeSpace_iff (Fin 2) (Fin 2) (Fin 2)
      (fun _ => 1 / 2) typeLaw ?_ ?_ ?_ ?_).2 ?_
    · intro ω t₁ t₂
      unfold typeLaw
      split <;> norm_num
    · norm_num [typeLaw, Fin.sum_univ_two]
    · intro ω
      norm_num [typeLaw, Fin.sum_univ_two]
    · intro ω
      norm_num
    · intro t₁
      right
      intro t₂ ht₂ s hs
      have h₁ : t₂ = t₁ := by
        by_contra h
        simp [typeLaw, h] at ht₂
      have h₂ : s = t₁ := by
        by_contra h
        simp [typeLaw, h] at hs
      exact h₁.trans h₂.symm
  · intro t₁ h
    have h₀ : 0 < ∑ t₂, typeLaw 0 t₁ t₂ := by
      norm_num [typeLaw, Fin.sum_univ_two]
    have h₁ : 0 < ∑ t₂, typeLaw 1 t₁ t₂ := by
      norm_num [typeLaw, Fin.sum_univ_two]
    exact (by decide : (0 : Fin 2) ≠ 1) (h h₀ h₁)

private theorem uniform_failure : ¬StrongBlackwellDominates uniformLaw := by
  intro h
  have hs := (strongBlackwellDominance_typeSpace_iff (Fin 2) (Fin 2) (Fin 2)
    (fun _ => 1 / 2) uniformLaw (by intro ω t₁ t₂; norm_num [uniformLaw])
    (by norm_num [uniformLaw, Fin.sum_univ_two])
    (by intro ω; norm_num [uniformLaw, Fin.sum_univ_two])
    (by intro ω; norm_num)).1 h 0
  rcases hs with hs | hs
  · have h₀ : 0 < ∑ t₂, uniformLaw 0 0 t₂ := by
      norm_num [uniformLaw, Fin.sum_univ_two]
    have h₁ : 0 < ∑ t₂, uniformLaw 1 0 t₂ := by
      norm_num [uniformLaw, Fin.sum_univ_two]
    exact (by decide : (0 : Fin 2) ≠ 1) (hs h₀ h₁)
  · have h₀ : 0 < ∑ ω, uniformLaw ω 0 0 := by
      norm_num [uniformLaw, Fin.sum_univ_two]
    have h₁ : 0 < ∑ ω, uniformLaw ω 0 1 := by
      norm_num [uniformLaw, Fin.sum_univ_two]
    exact (by decide : (0 : Fin 2) ≠ 1) (hs h₀ h₁)

end DomainsTest.Economics.StrongBlackwellDominanceTypeSpaces
