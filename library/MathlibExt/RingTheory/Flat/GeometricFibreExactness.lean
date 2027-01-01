/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import MathlibExt.RingTheory.Flat.ExactOfFibers

/-!
# Exactness of complexes of flat modules on geometric fibres

Let `A` be a Noetherian ring. A complex `M₀ → M₁ → M₂` of flat `A`-modules, not necessarily
finitely generated, is exact at `M₀` and `M₁` as soon as this holds after the base change to every
algebraically closed field over `A`, and there is the same statement one degree further for a
complex with four terms. These are geometric-fibre corollaries of
`Module.Flat.exact_lTensor_of_forall_residueField`.

## Main results

* `Module.Flat.injective_and_exact_of_isAlgClosed`: exactness in degrees zero and one
* `Module.Flat.exact_of_isAlgClosed`: exactness in degree two
-/

@[expose] public section

universe u

namespace Module.Flat

variable {A : Type u} [CommRing A]

section Main

variable [IsNoetherianRing A] {M₀ M₁ M₂ M₃ : Type u} [AddCommGroup M₀] [Module A M₀]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃]
  [Module.Flat A M₀] [Module.Flat A M₁] [Module.Flat A M₂]

/-- **Exactness of flat complexes on geometric fibres.** Let `A` be a Noetherian ring and
`M₀ → M₁ → M₂` a complex of flat `A`-modules. If, for every algebraically closed field `Ω` over
`A`, the map `Ω ⊗ M₀ → Ω ⊗ M₁` is injective and `Ω ⊗ M₀ → Ω ⊗ M₁ → Ω ⊗ M₂` is exact, then
`M₀ → M₁` is injective and `M₀ → M₁ → M₂` is exact. -/
theorem injective_and_exact_of_isAlgClosed (d₀ : M₀ →ₗ[A] M₁) (d₁ : M₁ →ₗ[A] M₂)
    (h₁₀ : d₁ ∘ₗ d₀ = 0)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra A Ω],
      Function.Injective (d₀.lTensor Ω) ∧ Function.Exact (d₀.lTensor Ω) (d₁.lTensor Ω)) :
    Function.Injective d₀ ∧ Function.Exact d₀ d₁ := by
  let z : PUnit.{u + 1} →ₗ[A] M₀ := 0
  have key := exact_lTensor_of_forall_residueField z d₀ d₁ (LinearMap.comp_zero _) h₁₀ (fun p => by
    let K := AlgebraicClosure p.asIdeal.ResidueField
    refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, (h K).2⟩
    · exact Function.injective_of_subsingleton _
    · rw [show z = 0 from rfl, LinearMap.lTensor_zero, LinearMap.exact_zero_iff_injective]
      exact (h K).1) A
  have hinj := key.2.1
  rw [show z = 0 from rfl, LinearMap.lTensor_zero, LinearMap.exact_zero_iff_injective] at hinj
  exact ⟨(Module.FaithfullyFlat.lTensor_injective_iff_injective A A d₀).mp hinj,
    Module.FaithfullyFlat.lTensor_reflects_exact A A d₀ d₁ key.2.2⟩

/-- **Exactness of flat complexes on geometric fibres, in degree two.** Let `A` be a Noetherian
ring and `M₀ → M₁ → M₂ → M₃` a complex of flat `A`-modules. If, for every algebraically closed
field `Ω` over `A`, the map `Ω ⊗ M₀ → Ω ⊗ M₁` is injective and
`Ω ⊗ M₀ → Ω ⊗ M₁ → Ω ⊗ M₂ → Ω ⊗ M₃` is exact, then `M₁ → M₂ → M₃` is exact. -/
theorem exact_of_isAlgClosed [Module.Flat A M₃] (d₀ : M₀ →ₗ[A] M₁) (d₁ : M₁ →ₗ[A] M₂)
    (d₂ : M₂ →ₗ[A] M₃) (h₁₀ : d₁ ∘ₗ d₀ = 0) (h₂₁ : d₂ ∘ₗ d₁ = 0)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra A Ω],
      Function.Injective (d₀.lTensor Ω) ∧ Function.Exact (d₀.lTensor Ω) (d₁.lTensor Ω) ∧
        Function.Exact (d₁.lTensor Ω) (d₂.lTensor Ω)) :
    Function.Exact d₁ d₂ := by
  refine Module.FaithfullyFlat.lTensor_reflects_exact A A d₁ d₂
    (exact_lTensor_of_forall_residueField d₀ d₁ d₂ h₁₀ h₂₁ (fun p => ?_) A).2.2
  let K := AlgebraicClosure p.asIdeal.ResidueField
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, h K⟩

end Main

end Module.Flat
