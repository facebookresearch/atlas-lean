/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarEndpointReadout
public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarMiddleEndRing

/-!
# Endpoint endomorphism-ring product for coprime exact rows

Every pair of original endpoint endomorphisms extends through the computed
splitting to a full row coefficient action. Faithful endpoint readout gives
a ring equivalence with the product of the original endpoint rings. Native
End wrappers retain the reversed categorical composition convention.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} (hS : S.ShortExact) (n m a b : ℤ)
variable (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)

include hS hn hm in
/-- Original endpoint endomorphisms give the actual full row action through its splitting. -/
def coprimeScalarEndpointCoefficient (hbez : a * n + b * m = 1)
    (α : End S.X₁) (γ : End S.X₃) : S ⟶ S := by
  let σ := coprimeScalarSplitting S hS n m a b hn hm hbez
  refine ShortComplex.homMk α.asHom
    (σ.r ≫ (α.asHom ≫ S.f) + S.g ≫ (γ.asHom ≫ σ.s)) γ.asHom ?_ ?_
  · simp only [Preadditive.comp_add, ← Category.assoc, σ.f_r, S.zero,
      Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero]
  · simp only [Preadditive.add_comp, Category.assoc, S.zero, σ.s_g,
      Limits.comp_zero, Limits.zero_comp, Category.comp_id, zero_add]

/-- The full endpoint action retains its original first endomorphism. -/
@[simp] theorem coprimeScalarEndpointCoefficient_τ₁ (hbez : a * n + b * m = 1)
    (α : End S.X₁) (γ : End S.X₃) :
    (coprimeScalarEndpointCoefficient hS n m a b hn hm hbez α γ).τ₁ = α.asHom := rfl

/-- The full endpoint action retains its original third endomorphism. -/
@[simp] theorem coprimeScalarEndpointCoefficient_τ₃ (hbez : a * n + b * m = 1)
    (α : End S.X₁) (γ : End S.X₃) :
    (coprimeScalarEndpointCoefficient hS n m a b hn hm hbez α γ).τ₃ = γ.asHom := rfl

/-- The actual middle action is its original first-plus-third summand formula. -/
theorem coprimeScalarEndpointCoefficient_τ₂ (hbez : a * n + b * m = 1)
    (α : End S.X₁) (γ : End S.X₃) :
    (coprimeScalarEndpointCoefficient hS n m a b hn hm hbez α γ).τ₂ =
      (coprimeScalarSplitting S hS n m a b hn hm hbez).r ≫ (α.asHom ≫ S.f) +
        S.g ≫ (γ.asHom ≫ (coprimeScalarSplitting S hS n m a b hn hm hbez).s) := rfl

include hS hn hm in
/-- Original endpoint readout derives the actual product of endomorphism rings. -/
def coprimeScalarEndpointRingEquiv (hbez : a * n + b * m = 1) :
    End S ≃+* (End S.X₁ × End S.X₃) where
  toFun φ := (End.of φ.asHom.τ₁, End.of φ.asHom.τ₃)
  invFun x := End.of (coprimeScalarEndpointCoefficient hS n m a b hn hm hbez x.1 x.2)
  left_inv φ := by
    apply End.ext
    exact coprimeScalarRowHom_endpoint_ext hS hS n m a b hn hn hm hm hbez
      (coprimeScalarEndpointCoefficient hS n m a b hn hm hbez
        (End.of φ.asHom.τ₁) (End.of φ.asHom.τ₃)) φ.asHom rfl rfl
  right_inv x := by
    rcases x with ⟨α, γ⟩
    apply Prod.ext <;> apply End.ext <;> rfl
  map_mul' φ ψ := by
    apply Prod.ext <;> apply End.ext <;> rfl
  map_add' φ ψ := by
    apply Prod.ext <;> apply End.ext <;> rfl

/-- Product-ring readout keeps the two original endpoint endomorphism wrappers. -/
@[simp] theorem coprimeScalarEndpointRingEquiv_apply (hbez : a * n + b * m = 1)
    (φ : End S) :
    coprimeScalarEndpointRingEquiv hS n m a b hn hm hbez φ =
      (End.of φ.asHom.τ₁, End.of φ.asHom.τ₃) := rfl

/-- The inverse product-ring readout is the computed original row coefficient action. -/
@[simp] theorem coprimeScalarEndpointRingEquiv_symm_apply (hbez : a * n + b * m = 1)
    (α : End S.X₁) (γ : End S.X₃) :
    (coprimeScalarEndpointRingEquiv hS n m a b hn hm hbez).symm (α, γ) =
      End.of (coprimeScalarEndpointCoefficient hS n m a b hn hm hbez α γ) := rfl

end CategoryTheory.ShortComplex
