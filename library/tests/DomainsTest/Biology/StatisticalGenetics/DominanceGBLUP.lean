/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.DominanceGBLUP
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for additive–dominance confounding in the DGBLUP marker model

Three individuals and three markers exercise every genotype-pair case of
`not_injective_of_two_genotype_classes` on a non-degenerate instance: the marker columns
take values in `{0, 1}`, `{0, 2}` and `{1, 2}` respectively, each attaining both classes.
The heterozygosity pattern is checked entrywise in each case, and two corollaries are
derived: dominance effects are absorbed into an intercept shift plus additive effects, and
the map from fixed, additive and dominance coefficients to fitted genotype means is not
injective.

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1)
(2020), 215–230, https://doi.org/10.1534/genetics.120.303025.
-/

namespace DomainsTest.Biology.DominanceGBLUP

open Matrix Domains.Biology.DominanceGBLUP

private def X : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 2], ![1, 2, 1], ![1, 0, 2]]
private noncomputable def Z : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if X i j = 1 then 1 else 0
private def Q : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ => 1

private theorem hclasses : ∀ j, ∃ r s : Fin 3, r ≠ s ∧
    ∀ i, X i j = (r.val : ℝ) ∨ X i j = (s.val : ℝ) := by
  intro j
  fin_cases j
  · exact ⟨0, 1, by decide, fun i => by fin_cases i <;> simp [X]⟩
  · exact ⟨0, 2, by decide, fun i => by fin_cases i <;> simp [X]⟩
  · exact ⟨1, 2, by decide, fun i => by fin_cases i <;> simp [X]⟩

private theorem hheterozygosity : ∀ i j, Z i j = if X i j = 1 then 1 else 0 :=
  fun _ _ => rfl

private theorem hintercept : ∀ i, Q i 0 = 1 := fun _ => rfl

private theorem obtained : ∃ a c : Fin 3 → ℝ,
    (∀ i j, Z i j = a j * X i j + c j) ∧
    Z = X * diagonal a + vecMulVec (fun _ => 1) c ∧
    (∀ γ : Fin 3 → ℝ,
      Z *ᵥ γ = X *ᵥ (diagonal a *ᵥ γ) + fun _ => dotProduct c γ) ∧
    (∀ (δ : Fin 1 → ℝ) (β γ : Fin 3 → ℝ),
      Q *ᵥ δ + X *ᵥ β + Z *ᵥ γ =
        Q *ᵥ (δ + dotProduct c γ • Pi.single 0 1) + X *ᵥ (β + diagonal a *ᵥ γ)) ∧
    ¬ Function.Injective
      (fun θ : (Fin 1 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        Q *ᵥ θ.1 + X *ᵥ θ.2.1 + Z *ᵥ θ.2.2) :=
  not_injective_of_two_genotype_classes (by decide : 0 < 3) X Z Q 0 hintercept
    hclasses hheterozygosity

example : Z 0 0 = 0 ∧ Z 1 0 = 1 := by
  have e0 : X 0 0 = (0 : ℝ) := rfl
  have e1 : X 1 0 = (1 : ℝ) := rfl
  rw [hheterozygosity 0 0, hheterozygosity 1 0, e0, e1]
  constructor <;> norm_num

example : Z 0 1 = 0 ∧ Z 1 1 = 0 := by
  have e0 : X 0 1 = (0 : ℝ) := rfl
  have e1 : X 1 1 = (2 : ℝ) := rfl
  rw [hheterozygosity 0 1, hheterozygosity 1 1, e0, e1]
  constructor <;> norm_num

example : Z 0 2 = 0 ∧ Z 1 2 = 1 := by
  have e0 : X 0 2 = (2 : ℝ) := rfl
  have e1 : X 1 2 = (1 : ℝ) := rfl
  rw [hheterozygosity 0 2, hheterozygosity 1 2, e0, e1]
  constructor <;> norm_num

example (δ : Fin 1 → ℝ) (β γ : Fin 3 → ℝ) :
    ∃ δ' : Fin 1 → ℝ, ∃ β' : Fin 3 → ℝ,
      Q *ᵥ δ + X *ᵥ β + Z *ᵥ γ = Q *ᵥ δ' + X *ᵥ β' := by
  obtain ⟨a, c, -, -, -, habsorb, -⟩ := obtained
  exact ⟨_, _, habsorb δ β γ⟩

example : ¬ Function.Injective
    (fun θ : (Fin 1 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      Q *ᵥ θ.1 + X *ᵥ θ.2.1 + Z *ᵥ θ.2.2) := by
  obtain ⟨-, _, _, _, _, _, hnotinj⟩ := obtained
  exact hnotinj

end DomainsTest.Biology.DominanceGBLUP
