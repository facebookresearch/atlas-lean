/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Kummer
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.FunctionFieldKummer
public import MathlibExt.AlgebraicGeometry.Curve.IsCurveOverOfTranscendental
public import MathlibExt.AlgebraicGeometry.Curve.ExistsRestrict
public import MathlibExt.AlgebraicGeometry.Curve.RatFuncPlaceInfty
public import Mathlib.NumberTheory.FunctionField
import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.EffectiveDivisors

/-!
# The centraliser of the absolute Galois group of a global function field

Let `K` be a global function field (`FunctionField F K` with `F` finite) and `K'` a separable
closure of `K`. A ring automorphism of `K'` that commutes with every element of `Gal(K'/K)` is the
identity. Consequently, for a field extension `K₂'/K₂`, a group isomorphism
`Gal(K'/K) ≃* Gal(K₂'/K₂)` is `g ↦ σ⁻¹ ∘ g ∘ σ` for at most one ring isomorphism `σ : K₂' ≃+* K'`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve IntermediateField

-- A global function field is the function field of a curve over `F` and has a place.
theorem isCurveOver_and_nonempty_place_of_functionField {F M : Type*} [Field F] [Finite F]
    [Field M] [Algebra F M] [Algebra (RatFunc F) M] [IsScalarTower F (RatFunc F) M]
    [FunctionField F M] : IsCurveOver F M ∧ Nonempty (Place F M) := by
  have htr : Transcendental F (algebraMap (RatFunc F) M RatFunc.X) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc F) M).injective).mpr
      RatFunc.transcendental_X
  have hfd : FiniteDimensional F⟮algebraMap (RatFunc F) M RatFunc.X⟯ M :=
    FunctionField.FiniteDimensional.adjoin_algebraMap_X
  have hC := isCurveOver_of_transcendental_of_perfectField htr hfd
  have : Algebra.EssFiniteType F M :=
    Algebra.EssFiniteType.comp F F⟮algebraMap (RatFunc F) M RatFunc.X⟯ M
  have := infinite_place F M
  exact ⟨hC, inferInstance⟩

private theorem eq_refl_of_commute_aux {F M K' : Type*} [Field F] [Finite F] [Field M]
    [Field K'] [Algebra F M] [Algebra (RatFunc F) M] [IsScalarTower F (RatFunc F) M]
    [FunctionField F M] [Algebra M K'] [IsSepClosure M K'] (τ : K' ≃+* K')
    (hcomm : ∀ (g : Gal(K'/M)) (y : K'), τ (g y) = g (τ y))
    (α : M ≃+* M) (hα : ∀ x : M, τ (algebraMap M K' x) = algebraMap M K' (α x)) :
    α = RingEquiv.refl M := by
  obtain ⟨_, _⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := M)
  apply ringEquiv_eq_refl_of_forall_exists_pow (k := F) α
  intro n hn
  have : NeZero (n : M) := ⟨hn⟩
  exact exists_pow_mul_pow_of_commute τ hcomm α.toRingHom hα n

-- The absolute Galois group of a global function field has trivial centraliser. Let `K` be a
-- global function field over a finite field `F` and `K'` a separable closure of `K`. A ring
-- automorphism `τ` of `K'` that commutes with every element of `Gal(K'/K)` is the identity.
private theorem ringEquiv_eq_refl_of_commute {F K K' : Type*} [Field F] [Finite F] [Field K]
    [Field K']
    [Algebra (RatFunc F) K] [FunctionField F K] [Algebra K K'] [IsSepClosure K K']
    (τ : K' ≃+* K') (hcomm : ∀ (g : Gal(K'/K)) (y : K'), τ (g y) = g (τ y)) :
    τ = RingEquiv.refl K' := by
  have hcomm' : ∀ (g : Gal(K'/K)) (y : K'), τ.symm (g y) = g (τ.symm y) := by
    intro g y
    apply τ.injective
    rw [RingEquiv.apply_symm_apply, hcomm, RingEquiv.apply_symm_apply]
  have hmem : ∀ (ρ : K' ≃+* K'), (∀ (g : Gal(K'/K)) (y : K'), ρ (g y) = g (ρ y)) →
      ∀ (L : IntermediateField K K'), ∀ z ∈ L, ρ z ∈ L := by
    intro ρ hρ L z hz
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [← hρ, (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg z hz]
  ext y
  set L : IntermediateField K K' := IntermediateField.adjoin K {y} with hL
  let α : L ≃+* L :=
    { toFun := fun z => ⟨τ z, hmem τ hcomm L z z.2⟩
      invFun := fun z => ⟨τ.symm z, hmem τ.symm hcomm' L z z.2⟩
      left_inv := fun z => Subtype.ext (τ.symm_apply_apply (z : K'))
      right_inv := fun z => Subtype.ext (τ.apply_symm_apply (z : K'))
      map_mul' := fun a b => Subtype.ext (map_mul τ (a : K') b)
      map_add' := fun a b => Subtype.ext (map_add τ (a : K') b) }
  let : Algebra (RatFunc F) L := ((algebraMap K L).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K L := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have : FunctionField F L := Module.Finite.trans K L
  let : Algebra F L := ((algebraMap (RatFunc F) L).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsSepClosure L K' :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L K'⟩
  have hcommL : ∀ (g : Gal(K'/L)) (y : K'), τ (g y) = g (τ y) :=
    fun g y => hcomm (g.restrictScalars K) y
  have hα := eq_refl_of_commute_aux (F := F) τ hcommL α (fun _ => rfl)
  have hy : y ∈ L := IntermediateField.mem_adjoin_simple_self K y
  have := congrArg (fun f : L ≃+* L => ((f ⟨y, hy⟩ : L) : K')) hα
  simpa [α] using this

-- Uniqueness. For a global function field `K₁`, at most one ring isomorphism `σ : K₂' ≃+* K₁'` has
-- `ϕ g = σ⁻¹ ∘ g ∘ σ` for all `g`.
theorem ringEquiv_eq_of_forall_conj {F₁ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Finite F₁] [Field K₁]
    [Field K₂] [Field K₁'] [Field K₂'] [Algebra (RatFunc F₁) K₁] [FunctionField F₁ K₁]
    [Algebra K₁ K₁'] [IsSepClosure K₁ K₁'] [Algebra K₂ K₂']
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) {σ₁ σ₂ : K₂' ≃+* K₁'}
    (h₁ : ∀ g : Gal(K₁'/K₁), (ϕ g).toRingEquiv = σ₁.trans (g.toRingEquiv.trans σ₁.symm))
    (h₂ : ∀ g : Gal(K₁'/K₁), (ϕ g).toRingEquiv = σ₂.trans (g.toRingEquiv.trans σ₂.symm)) :
    σ₁ = σ₂ := by
  have hτ := ringEquiv_eq_refl_of_commute (F := F₁) (K := K₁) (σ₁.symm.trans σ₂) ?_
  · ext y
    have := congrArg (fun f : K₁' ≃+* K₁' => f (σ₁ y)) hτ
    simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingEquiv.refl_apply] at this
    exact this.symm
  · intro g x
    have e1 := congrArg (fun f : K₂' ≃+* K₂' => f (σ₁.symm x)) ((h₁ g).symm.trans (h₂ g))
    simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply] at e1
    have e2 : σ₁.symm (g x) = σ₂.symm (g (σ₂ (σ₁.symm x))) := e1
    simp only [RingEquiv.trans_apply]
    rw [e2, RingEquiv.apply_symm_apply]

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
