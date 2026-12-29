/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ExtendedRestrictedQuotient

/-!
# The unit of scalar extension along a surjection

For a surjective map of commutative rings, the adjunction unit is
a quotient by the multiples of its kernel ideal. This gives a test
for vanishing after scalar extension.
-/

@[expose] public noncomputable section

open CategoryTheory Function

namespace ModuleCat

universe u

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- If `f` is surjective then the extension-restriction unit on any
module is surjective with kernel the multiples by `ker f`. Use
`surjectiveQuotientModuleIso` and `TensorProduct.quotTensorEquivQuotSMul`. -/
theorem surjective_ker_unit (hf : Surjective f) (M : ModuleCat.{u} R) :
    Surjective ((extendRestrictScalarsAdj f).unit.app M) ∧
    LinearMap.ker ((extendRestrictScalarsAdj f).unit.app M).hom = RingHom.ker f • ⊤ := by
  let := f.toAlgebra
  let I := RingHom.ker f
  let T : Submodule R M := I • ⊤
  let a : (R ⧸ I) ≃ₗ[R] S := (surjectiveQuotientModuleIso R S f hf).toLinearEquiv
  let e := (TensorProduct.quotTensorEquivQuotSMul M I).symm.trans
    (TensorProduct.congr a (LinearEquiv.refl R M))
  have h : ((extendRestrictScalarsAdj f).unit.app M).hom = e.toLinearMap.comp T.mkQ := by
    have ha : a 1 = 1 := by
      rw [← map_one (Ideal.Quotient.mk I)]
      exact (surjectiveQuotientModuleIso_hom_mk R S f hf 1).trans (map_one f)
    apply LinearMap.ext
    intro x
    change _ = e (Submodule.Quotient.mk x)
    rw [LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_symm_mk,
      TensorProduct.congr_tmul, ha]
    rfl
  constructor
  · change Surjective ((extendRestrictScalarsAdj f).unit.app M).hom
    rw [h]
    exact e.surjective.comp T.mkQ_surjective
  · rw [h]
    exact (LinearEquiv.ker_comp e T.mkQ).trans (Submodule.ker_mkQ T)

/-- Scalar extension along a surjection kills a map if its range
is contained in the multiples by the kernel ideal. -/
theorem extendScalars_map_zero (hf : Surjective f) {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (hg : LinearMap.range g.hom ≤ RingHom.ker f • ⊤) : (extendScalars f).map g = 0 := by
  let η := (extendRestrictScalarsAdj f).unit
  have h := η.naturality g
  rw [← (surjective_ker_unit f hf N).2] at hg
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (surjective_ker_unit f hf M).1 y
  exact (ConcreteCategory.congr_hom h x).symm.trans
    (LinearMap.mem_ker.mp (hg (LinearMap.mem_range_self g.hom x)))

variable {M N P : ModuleCat.{u} R} (a : M ⟶ N) (b : N ⟶ P)

/-- Postcomposition by an isomorphism preserves both surjectivity
and the description of a kernel by a given submodule. -/
theorem surjective_ker_comp_iso [IsIso b] (T : Submodule R M)
    (h : Surjective a ∧ LinearMap.ker a.hom = T) :
    Surjective (a ≫ b) ∧ LinearMap.ker (a ≫ b).hom = T := by
  have hb := ConcreteCategory.bijective_of_isIso b
  refine ⟨hb.2.comp h.1, ?_⟩
  rw [← h.2]
  ext x
  exact ⟨fun hx => hb.1 ((LinearMap.mem_ker.mp hx).trans (map_zero b.hom).symm),
    fun hx => (congrArg b (LinearMap.mem_ker.mp hx)).trans (map_zero b.hom)⟩

/-- A map is an isomorphism if precomposition with a surjection
is surjective and does not enlarge the kernel. -/
theorem isIso_of_surjective_ker_comp (ha : Surjective a) (h : Surjective (a ≫ b))
    (he : LinearMap.ker (a ≫ b).hom ≤ LinearMap.ker a.hom) : IsIso b := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, fun y => ?_⟩
  · change Injective b.hom
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := ha x
    exact LinearMap.mem_ker.mp (he (show y ∈ LinearMap.ker (a ≫ b).hom from hx))
  · obtain ⟨x, rfl⟩ := h y
    exact ⟨a x, rfl⟩

end ModuleCat
