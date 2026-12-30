/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated

import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Functions on the intersection of two affine open subsets

On a scheme that is separated over an affine scheme, every function on the intersection of two
affine open subsets is a sum of products of a function on the first and a function on the second.
-/

public section

universe u

namespace MathlibExt.AlgebraicGeometry.AffineIntersection

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (i : X ⟶ Spec R) [IsSeparated i]

include i in
theorem isSeparated_of_isSeparated : X.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from i]
  infer_instance

include i in
/-- A function on the intersection of two affine open subsets is a sum of products of functions on
the two subsets. -/
theorem exists_eq_sum_mul {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x : Γ(X, U ⊓ V)) : ∃ S : Finset (Γ(X, U) × Γ(X, V)),
      x = ∑ k ∈ S, X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op k.1 *
        X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op k.2 := by
  have : X.IsSeparated := isSeparated_of_isSeparated i
  have hUV : IsAffineOpen (U ⊓ V) := hU.inf hV
  -- The rings of functions as algebras over the base.
  let φU : R ⟶ Γ(X, U) := Spec.preimage (hU.fromSpec ≫ i)
  let φV : R ⟶ Γ(X, V) := Spec.preimage (hV.fromSpec ≫ i)
  have hφU : hU.fromSpec ≫ i = Spec.map φU := (Spec.map_preimage _).symm
  have hφV : hV.fromSpec ≫ i = Spec.map φV := (Spec.map_preimage _).symm
  algebraize [φU.hom, φV.hom]
  let inl : Γ(X, U) ⟶ .of (Γ(X, U) ⊗[R] Γ(X, V)) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let inr : Γ(X, V) ⟶ .of (Γ(X, U) ⊗[R] Γ(X, V)) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have hsq : IsPullback (Spec.map inl) (Spec.map inr) (hU.fromSpec ≫ i) (hV.fromSpec ≫ i) := by
    rw [hφU, hφV]
    exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct R Γ(X, U) Γ(X, V))
  -- The intersection as a fibre product.
  let e₁ : Spec Γ(X, U ⊓ V) ≅ pullback hU.fromSpec hV.fromSpec :=
    IsOpenImmersion.isoOfRangeEq hUV.fromSpec (pullback.fst hU.fromSpec hV.fromSpec ≫ hU.fromSpec)
      (by
        rw [IsOpenImmersion.range_pullback_to_base_of_left, hUV.range_fromSpec, hU.range_fromSpec,
          hV.range_fromSpec]
        rfl)
  have he₁ : e₁.hom ≫ pullback.fst _ _ ≫ hU.fromSpec = hUV.fromSpec :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let T : Spec Γ(X, U ⊓ V) ⟶ Spec (.of (Γ(X, U) ⊗[R] Γ(X, V))) :=
    e₁.hom ≫ pullback.mapDesc hU.fromSpec hV.fromSpec i ≫ hsq.isoPullback.inv
  have hT₁ : T ≫ Spec.map inl =
      Spec.map (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) := by
    rw [← cancel_mono hU.fromSpec, hU.map_fromSpec hUV, ← he₁]
    simp only [T, Category.assoc, IsPullback.isoPullback_inv_fst_assoc, pullback.lift_fst_assoc,
      Category.comp_id]
  have hT₂ : T ≫ Spec.map inr =
      Spec.map (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) := by
    rw [← cancel_mono hV.fromSpec, hV.map_fromSpec hUV, ← he₁, pullback.condition]
    simp only [T, Category.assoc, IsPullback.isoPullback_inv_snd_assoc, pullback.lift_snd_assoc,
      Category.comp_id]
  have hT : IsClosedImmersion T := by
    have h₁ : IsClosedImmersion (pullback.mapDesc hU.fromSpec hV.fromSpec i) := inferInstance
    infer_instance
  -- The corresponding map of rings is surjective.
  let ψ : (.of (Γ(X, U) ⊗[R] Γ(X, V)) : CommRingCat) ⟶ Γ(X, U ⊓ V) := Spec.preimage T
  have hψ : Spec.map ψ = T := Spec.map_preimage T
  have hψ₁ : inl ≫ ψ = X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op :=
    Spec.map_injective (by rw [Spec.map_comp, hψ, hT₁])
  have hψ₂ : inr ≫ ψ = X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op :=
    Spec.map_injective (by rw [Spec.map_comp, hψ, hT₂])
  have hsurj : Function.Surjective ψ := by
    have h₁ := (IsClosedImmersion.isAffine_surjective_of_isAffine T).2
    rw [← hψ] at h₁
    intro y
    obtain ⟨z, hz⟩ := h₁ ((Scheme.ΓSpecIso _).inv y)
    refine ⟨(Scheme.ΓSpecIso _).hom z, ?_⟩
    have h₂ : ψ ((Scheme.ΓSpecIso _).hom z) =
        (Scheme.ΓSpecIso _).hom ((Spec.map ψ).appTop z) :=
      congr($(Scheme.ΓSpecIso_naturality ψ) z).symm
    rw [h₂, hz]
    exact congr($((Scheme.ΓSpecIso Γ(X, U ⊓ V)).inv_hom_id) y)
  obtain ⟨t, rfl⟩ := hsurj x
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  refine ⟨S, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h₁ : (k.1 ⊗ₜ[R] k.2 : Γ(X, U) ⊗[R] Γ(X, V)) = inl k.1 * inr k.2 := by
    change _ = (k.1 ⊗ₜ[R] 1) * (1 ⊗ₜ[R] k.2)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h₁, map_mul, ← hψ₁, ← hψ₂]
  rfl

end MathlibExt.AlgebraicGeometry.AffineIntersection
