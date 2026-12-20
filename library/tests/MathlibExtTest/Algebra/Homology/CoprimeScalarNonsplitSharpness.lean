/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarEndpointReadout
public import MathlibExtTest.Algebra.Homology.ScalarModFourNonsplitLayer
public import Mathlib.Tactic

/-!
# Nonsplit mod-four sharpness of coprime endpoint readout

The existing actual ZMod2 to ZMod4 to ZMod2 row has no section. Its two
nonzero endpoints cannot admit any pair of coprime scalar annihilators.
The existing doubling coefficient action has zero endpoint components and a
nonzero middle value, so original endpoint readout fails without the primitive
support assumptions of the new exact-row decomposition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open MathlibExtTest.ScalarModFourNonsplitLayer

namespace MathlibExtTest.CoprimeScalarNonsplitSharpness

/-- The actual previously constructed finite row, with its original inclusion and projection. -/
abbrev originalRow : ShortComplex (ModuleCat ℤ) := layerRow

/-- The actual original row remains short exact. -/
lemma originalRow_shortExact : originalRow.ShortExact := layerRow_shortExact

/-- Two annihilates the original nonzero endpoint identity. -/
lemma endpoint_two_annihilator : (2 : ℤ) • 𝟙 M₂ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> decide

/-- Three does not annihilate that same original nonzero endpoint. -/
lemma endpoint_three_not_annihilator : (3 : ℤ) • 𝟙 M₂ ≠ 0 := by
  intro h
  have he := congrArg (fun f : M₂ ⟶ M₂ => f.hom (1 : ZMod 2)) h
  change (3 : ℤ) • (1 : ZMod 2) = 0 at he
  exact (by decide : (3 : ℤ) • (1 : ZMod 2) ≠ 0) he

/-- The two identical original endpoint objects admit no coprime scalar support data. -/
theorem originalRow_no_coprime_endpoint_data :
    ¬ ∃ n m a b : ℤ, n • 𝟙 originalRow.X₁ = 0 ∧
      m • 𝟙 originalRow.X₃ = 0 ∧ a * n + b * m = 1 := by
  rintro ⟨n, m, a, b, hn, hm, hbez⟩
  have hz : 𝟙 M₂ = 0 :=
    hom_eq_zero_of_coprime_scalar_supports n m a b (𝟙 M₂) hn hm hbez
  have he := congrArg (fun f : M₂ ⟶ M₂ => f.hom (1 : ZMod 2)) hz
  change (1 : ZMod 2) = 0 at he
  exact (by decide : (1 : ZMod 2) ≠ 0) he

/-- The concrete same-two endpoint annihilators have no integer Bezout coefficients. -/
lemma same_two_no_bezout (a b : ℤ) : a * 2 + b * 2 ≠ 1 := by
  omega

/-- The original finite row has no native splitting data. -/
theorem originalRow_no_splitting : ¬ Nonempty originalRow.Splitting := by
  rintro ⟨s⟩
  exact layerRow_no_section ⟨s.s, s.s_g⟩

/-- The existing actual coefficient action has zero endpoints and a nonzero middle value. -/
theorem actual_zero_endpoints_nonzero_middle :
    doubleLayerCoefficient.τ₁ = 0 ∧ doubleLayerCoefficient.τ₃ = 0 ∧
      doubleLayerCoefficient.τ₂ (1 : ZMod 4) = 2 ∧ doubleLayerCoefficient.τ₂ ≠ 0 :=
  coefficient_zero_endpoints_nonzero_middle

/-- Original endpoint readout genuinely fails on the actual nonsplit finite row. -/
theorem originalRow_endpoint_readout_not_faithful :
    ∃ φ ψ : originalRow ⟶ originalRow, φ.τ₁ = ψ.τ₁ ∧ φ.τ₃ = ψ.τ₃ ∧ φ.τ₂ ≠ ψ.τ₂ := by
  have h := actual_zero_endpoints_nonzero_middle
  exact ⟨doubleLayerCoefficient, 0, h.1, h.2.1, h.2.2.2⟩

/-- The sharp finite control retains the original maps, nonsplit row and failed endpoint readout. -/
theorem nonsplit_coprime_support_sharpness :
    originalRow.ShortExact ∧ ¬ Nonempty originalRow.Splitting ∧
      (¬ ∃ n m a b : ℤ, n • 𝟙 originalRow.X₁ = 0 ∧
        m • 𝟙 originalRow.X₃ = 0 ∧ a * n + b * m = 1) ∧
      (∃ φ ψ : originalRow ⟶ originalRow,
        φ.τ₁ = ψ.τ₁ ∧ φ.τ₃ = ψ.τ₃ ∧ φ.τ₂ ≠ ψ.τ₂) :=
  ⟨originalRow_shortExact, originalRow_no_splitting,
    originalRow_no_coprime_endpoint_data, originalRow_endpoint_readout_not_faithful⟩

end MathlibExtTest.CoprimeScalarNonsplitSharpness
