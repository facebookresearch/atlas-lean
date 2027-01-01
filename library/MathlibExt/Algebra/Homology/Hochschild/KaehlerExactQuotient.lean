/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module


public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.Algebra.Tower

/-!
# Kähler differentials modulo exact differentials

The image of the universal derivation is a submodule for the ground ring.
An algebra homomorphism takes exact differentials to exact differentials
and induces a ground-linear map of the quotients.
-/

@[expose] public section

noncomputable section

namespace ModuleCat.Algebra.Hochschild

universe u v w

section Quotient

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

/-- The quotient of Kähler differentials by the ground-linear range of the universal derivation. -/
abbrev KaehlerExactQuotient : Type v :=
  KaehlerDifferential k A ⧸ LinearMap.range (KaehlerDifferential.D k A).toLinearMap

/-- The ground-linear quotient map onto Ω¹/dA. -/
def kaehlerClass : KaehlerDifferential k A →ₗ[k] KaehlerExactQuotient k A :=
  (LinearMap.range (KaehlerDifferential.D k A).toLinearMap).mkQ

/-- Every universal differential is zero in the quotient. -/
@[simp]
theorem kaehlerClass_D (a : A) :
    kaehlerClass k A (KaehlerDifferential.D k A a) = 0 := by
  change (Submodule.Quotient.mk (KaehlerDifferential.D k A a) : KaehlerExactQuotient k A) = 0
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩

end Quotient

section AlgebraMaps

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
  {B : Type w} [CommRing B] [Algebra k B]

/-- A k-algebra homomorphism induces a k-linear map on Kähler differentials. -/
def kaehlerMap (f : A →ₐ[k] B) : KaehlerDifferential k A →ₗ[k] KaehlerDifferential k B := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algHom f
  exact (KaehlerDifferential.map k k A B).restrictScalars k

/-- The map on Kähler differentials sends da to d(fa). -/
lemma kaehlerMap_D (f : A →ₐ[k] B) (a : A) :
    kaehlerMap f (KaehlerDifferential.D k A a) = KaehlerDifferential.D k B (f a) := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algHom f
  exact KaehlerDifferential.map_D k k A B a

/-- The map on Kähler differentials is semilinear over the algebra homomorphism. -/
lemma kaehlerMap_smul (f : A →ₐ[k] B) (a : A) (ω : KaehlerDifferential k A) :
    kaehlerMap f (a • ω) = f a • kaehlerMap f ω := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algHom f
  have h := (KaehlerDifferential.map k k A B).map_smul a ω
  exact h.trans (IsScalarTower.algebraMap_smul B a
    (KaehlerDifferential.map k k A B ω)).symm

/-- The map on differentials descends through the ground-linear exact-differential ranges. -/
def kaehlerExactMap (f : A →ₐ[k] B) : KaehlerExactQuotient k A →ₗ[k]
    KaehlerExactQuotient k B :=
  (LinearMap.range (KaehlerDifferential.D k A).toLinearMap).liftQ
    ((kaehlerClass k B).comp (kaehlerMap f)) (by
      intro ω hω
      obtain ⟨a, rfl⟩ := hω
      change kaehlerClass k B (kaehlerMap f (KaehlerDifferential.D k A a)) = 0
      rw [kaehlerMap_D, kaehlerClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨f a, rfl⟩)

/-- The map on quotients acts on differential representatives through the map on differentials. -/
lemma kaehlerExactMap_class (f : A →ₐ[k] B) (ω : KaehlerDifferential k A) :
    kaehlerExactMap f (kaehlerClass k A ω) = kaehlerClass k B (kaehlerMap f ω) := rfl

/-- The quotient map sends the class of a db to the class of f(a) d(f(b)). -/
theorem kaehlerExactMap_class_smul_D (f : A →ₐ[k] B) (a b : A) :
    kaehlerExactMap f (kaehlerClass k A (a • KaehlerDifferential.D k A b)) =
      kaehlerClass k B (f a • KaehlerDifferential.D k B (f b)) := by
  rw [kaehlerExactMap_class, kaehlerMap_smul, kaehlerMap_D]

end AlgebraMaps

end ModuleCat.Algebra.Hochschild

end
