/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Global functions on a proper geometrically integral scheme

Global functions form an integral extension of the ground field. Over an algebraic closure
one can check on a single nonempty affine open that the tensor product of the global functions
with that closure is a domain. Its elements are then constants, and faithful flatness descends
this conclusion to the ground field. This argument does not choose a rational point.

Reference: The Stacks Project, Lemma 33.26.2, <https://stacks.math.columbia.edu/tag/04L2>.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

/-- For an open immersion over a field `k` of the spectrum of a domain `R` into a geometrically
integral scheme, the tensor product `L ⊗[k] R` is a domain for every field `L` over `k`. -/
lemma tensorDomain_of_affineOpen {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsDomain R] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [GeometricallyIntegral f]
    (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
    (hj : Spec.map (CommRingCat.ofHom (algebraMap k R)) = j ≫ f)
    (L : Type u) [Field L] [Algebra k L] : IsDomain (L ⊗[k] R) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let r := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have : Nontrivial (L ⊗[k] R) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k L R
      (algebraMap k L).injective (algebraMap k R).injective
  have : IsIntegral (pullback g f) :=
    pullback_of_geometrically' (GeometricallyIntegral.geometrically_isIntegral (f := f)) L g
  let m := pullback.map g r g f (𝟙 _) j (𝟙 _) (by simp) (by simpa [r] using hj)
  let e := pullbackSpecIso k L R
  have : Nonempty ↥(pullback g r) := Nonempty.map (fun x ↦ e.inv x) inferInstance
  have : IsIntegral (pullback g r) := isIntegral_of_isOpenImmersion m
  exact (affine_isIntegral_iff _).1 (IsIntegral.of_isIso e.hom)

/-- An integral algebra `A` over a field `k` that embeds in an algebra `R` with `L ⊗[k] R` a domain,
for an algebraically closed field `L` over `k`, is `k` itself: the map from `k` to `A` is
bijective. -/
lemma bijective_of_integral_tensor {k A R L : Type u} [Field k] [CommRing A]
    [CommRing R] [Field L] [Algebra k A] [Algebra k R] [Algebra k L] [Algebra.IsIntegral k A]
    [IsAlgClosed L] [IsDomain (L ⊗[k] R)] (i : A →ₐ[k] R) (hi : Function.Injective i) :
    Function.Bijective (algebraMap k A) := by
  let m := Algebra.TensorProduct.map (AlgHom.id k L) i
  have hm : Function.Injective m :=
    Module.Flat.lTensor_preserves_injective_linearMap i.toLinearMap hi
  have : IsDomain (L ⊗[k] A) := Function.Injective.isDomain m.toRingHom hm
  apply Module.FaithfullyFlat.bijective_of_tensorProduct (R := k) (S := L)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- Over a field, a proper geometrically integral scheme has only constant global functions.
No rational point, perfectness or algebraic closedness of the field is assumed. -/
theorem HasConstantGlobalSections.of_geometricallyIntegral {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [GeometricallyIntegral f] :
    HasConstantGlobalSections f := by
  classical
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  let x : X := Classical.choice inferInstance
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let j := hU.fromSpec
  have : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ f)
  let : Algebra k Γ(X, U) := φ.hom.toAlgebra
  let : Algebra k Γ(X, ⊤) := (globalScalarMap f).toAlgebra
  have : Algebra.IsIntegral k Γ(X, ⊤) := by
    constructor
    change (globalScalarMap f).IsIntegral
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  let i : Γ(X, ⊤) →ₐ[k] Γ(X, U) :=
    { (j.appTop ≫ (Scheme.ΓSpecIso Γ(X, U)).hom).hom with
      commutes' c := by
        change (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ j.appTop ≫
          (Scheme.ΓSpecIso Γ(X, U)).hom).hom) c = φ.hom c
        rw [← Scheme.Hom.comp_appTop_assoc, ← hφ, Scheme.ΓSpecIso_naturality]
        simp }
  let := (isField_of_universallyClosed k f).toField
  have hi : Function.Injective i := i.injective
  let L := AlgebraicClosure k
  have : IsDomain (L ⊗[k] Γ(X, U)) := tensorDomain_of_affineOpen f j hφ L
  exact ⟨bijective_of_integral_tensor (L := L) i hi⟩

end MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
