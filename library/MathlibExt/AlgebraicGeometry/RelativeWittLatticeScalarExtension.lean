/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
public import MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
import MathlibExt.AlgebraicGeometry.RelativeWittLatticeMatrixAction
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Scalar extension of relative Witt lattices

Let `k` be a perfect field of characteristic `p` and `B` a complete discrete valuation ring
finite and totally ramified over `W(k)`, with uniformizer `π`. For a map of perfect `k`-algebras
`R → S`, scalar extension sends a relative Witt lattice over `R` to the span of its coordinate
images over `S`. This construction is functorial, preserves local rank, and preserves both
uniformizer bounds with the same exponent.

## References

- [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
  (§§0.5, 1.2.1, pp. 6–9)][zhu2014affine] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

open MathlibExt.LinearAlgebra.LocalizedLattices
open scoped TensorProduct

section BaseChange

variable {A B : Type} [CommRing A] [CommRing B] {r : A} {s : B} {n : ℕ}

private def coordinateImage (q : Localization.Away r →+* Localization.Away s)
    (P : Submodule A (Ambient A r n)) : Submodule B (Ambient B s n) :=
  Submodule.span B {v | ∃ x : P, v = fun i ↦ q (x.val i)}

private theorem image_le_iff {q : Localization.Away r →+* Localization.Away s}
    {P : Submodule A (Ambient A r n)} {Q : Submodule B (Ambient B s n)} :
    coordinateImage q P ≤ Q ↔ ∀ x ∈ P, (fun i ↦ q (x i)) ∈ Q := by
  rw [coordinateImage, Submodule.span_le]
  exact ⟨fun h x hx ↦ h ⟨⟨x, hx⟩, rfl⟩, fun h _ ⟨x, hx⟩ ↦ hx ▸ h x x.property⟩

private theorem range_properties [Algebra A B] (L : Lattice A r n)
    (φ : B ⊗[A] L.module →ₗ[B] Ambient B s n) (hs : IsRegular s)
    (hφ : IsBaseChange (Localization.Away s) φ) :
    Module.Finite B (LinearMap.range φ) ∧ Module.Projective B (LinearMap.range φ) ∧
      HasLocalRank B s n (LinearMap.range φ) ∧
      Function.Bijective (localizationMap B s n (LinearMap.range φ)) := by
  have hloc := (isLocalizedModule_iff_isBaseChange (.powers s) (Localization.Away s) φ).mpr hφ
  have hinj : Function.Injective φ := by
    apply (IsLocalizedModule.injective_iff_isRegular (.powers s) φ).mpr
    rintro ⟨_, j, rfl⟩
    exact Module.Flat.isSMulRegular_of_isRegular (hs.pow j)
  let e := LinearEquiv.ofInjective φ hinj
  have hfin := Module.Finite.equiv e
  have hproj := Module.Projective.of_equiv' e
  refine ⟨hfin, hproj, ?_, ?_⟩
  · intro x
    refine ⟨Module.free_of_flat_of_isLocalRing, ?_⟩
    rw [← Module.rankAtStalk_eq_finrank_tensorProduct x, Module.rankAtStalk_eq_of_equiv e.symm,
      Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_tensorProduct]
    exact (L.rank _).2
  · have h := (IsBaseChange.iff_of_equiv_comm (f := φ) (f' := (LinearMap.range φ).subtype)
        e (LinearEquiv.refl (Localization.Away s) _) rfl).mp hφ
    exact h.equiv.bijective

private theorem image_presentation {X Y : Type} [CommRing X] [CommRing Y] [Algebra A X]
    [Algebra B Y] (f : A →+* B) (q : X →+* Y)
    (hq : ∀ a, q (algebraMap A X a) = algebraMap B Y (f a))
    (P : Submodule A (Fin n → X)) (hP : IsBaseChange X P.subtype) :
    let _algAB := f.toAlgebra
    ∃ φ : B ⊗[A] P →ₗ[B] (Fin n → Y), IsBaseChange Y φ ∧
      LinearMap.range φ = Submodule.span B {v | ∃ x : P, v = fun i ↦ q (x.val i)} := by
  let algAB := f.toAlgebra
  let algXY := q.toAlgebra
  let algAY := ((algebraMap B Y).comp f).toAlgebra
  have towerB : IsScalarTower A B Y := .of_algebraMap_eq' rfl
  have towerX : IsScalarTower A X Y := .of_algebraMap_eq fun a ↦ (hq a).symm
  let g := (Algebra.linearMap X Y).compLeft (Fin n)
  let j := (g.restrictScalars A).comp P.subtype
  refine ⟨j.liftBaseChange B, ?_, ?_⟩
  · apply (TensorProduct.isBaseChange A P B).of_comp
    have hj : IsBaseChange Y j := hP.comp ((IsBaseChange.linearMap X Y).finitePow (Fin n))
    convert hj using 1
    exact LinearMap.ext fun x ↦ j.liftBaseChange_one_tmul B x
  · rw [LinearMap.range_liftBaseChange]
    congr 1
    ext v
    exact ⟨fun ⟨x, h⟩ ↦ ⟨x, h.symm⟩, fun ⟨x, h⟩ ↦ ⟨x, h.symm⟩⟩

private theorem image_scaled_standard (f : A →+* B)
    (q : Localization.Away r →+* Localization.Away s)
    (hq : ∀ a, q (algebraMap A _ a) = algebraMap B _ (f a)) (a : Localization.Away r) :
    coordinateImage q ((standard A r n).map (scale A r n a)) =
      (standard B s n).map (scale B s n (q a)) := by
  let t := (scale B s n (q a)).comp (standardMap B s n)
  apply le_antisymm
  · apply image_le_iff.mpr
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨_, ⟨f ∘ v, rfl⟩, funext fun i ↦ ?_⟩
    exact ((map_mul q _ _).trans (congrArg (q a * ·) (hq (v i)))).symm
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    change t v ∈ _
    rw [← (Pi.basisFun B (Fin n)).sum_repr v, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨⟨_, _, ⟨(Pi.basisFun A (Fin n)) i, rfl⟩, rfl⟩, funext fun j ↦ ?_⟩
    change q a * algebraMap B _ ((Pi.basisFun B (Fin n)) i j) =
      q (a * algebraMap A _ ((Pi.basisFun A (Fin n)) i j))
    simp only [map_mul, hq, Pi.basisFun_apply, Pi.single_apply]
    split <;> simp

private theorem image_bounds (f : A →+* B) (q : Localization.Away r →+* Localization.Away s)
    (hq : ∀ a, q (algebraMap A _ a) = algebraMap B _ (f a)) (hf : f r = s)
    {P : Submodule A (Ambient A r n)} {N : ℕ} (h : lower A r n N ≤ P ∧ P ≤ upper A r n N) :
    lower B s n N ≤ coordinateImage q P ∧ coordinateImage q P ≤ upper B s n N := by
  have mono : Monotone (coordinateImage (n := n) q) := by
    intro U V huv
    exact image_le_iff.mpr fun x hx ↦ Submodule.subset_span ⟨⟨x, huv hx⟩, rfl⟩
  have hr : q (algebraMap A _ r) = algebraMap B _ s := (hq r).trans (congrArg _ hf)
  have hi : q (IsLocalization.Away.invSelf r) = IsLocalization.Away.invSelf s := by
    apply left_inv_eq_right_inv _ (IsLocalization.Away.mul_invSelf s)
    rw [mul_comm, ← hr, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  simpa only [lower, upper, image_scaled_standard f q hq, map_pow, hr, hi] using
    And.intro (mono h.1) (mono h.2)

private theorem image_properties (f : A →+* B) (q : Localization.Away r →+* Localization.Away s)
    (hq : ∀ a, q (algebraMap A _ a) = algebraMap B _ (f a)) (hs : IsRegular s)
    (L : Lattice A r n) : Module.Finite B (coordinateImage q L.module) ∧
      Module.Projective B (coordinateImage q L.module) ∧
      HasLocalRank B s n (coordinateImage q L.module) ∧
      Function.Bijective (localizationMap B s n (coordinateImage q L.module)) := by
  let algAB := f.toAlgebra
  have hL : IsBaseChange (Localization.Away r) L.module.subtype :=
    IsBaseChange.of_equiv (LinearEquiv.ofBijective _ L.full) fun x ↦ by simp [localizationMap]
  obtain ⟨φ, hφ, he⟩ := image_presentation f q hq L.module hL
  change φ.range = coordinateImage q L.module at he
  rw [← he]
  exact range_properties L φ hs hφ

private theorem bounds_mono (L : Lattice A r n) {N M : ℕ} (h : N ≤ M)
    (hb : IsBoundedBy A r n L N) : IsBoundedBy A r n L M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    apply hb.1
    refine ⟨r ^ d • v, (standard A r n).smul_mem _ hv, ?_⟩
    change (algebraMap A (Localization.Away r) r ^ N) • (r ^ d • v) =
      (algebraMap A (Localization.Away r) r ^ (N + d)) • v
    rw [← IsScalarTower.algebraMap_smul (Localization.Away r) (r ^ d) v,
      smul_smul, map_pow, pow_add]
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := hb.2 hx
    refine ⟨r ^ d • v, (standard A r n).smul_mem _ hv, ?_⟩
    change (IsLocalization.Away.invSelf r ^ (N + d) : Localization.Away r) • (r ^ d • v) =
      (IsLocalization.Away.invSelf r ^ N : Localization.Away r) • v
    rw [← IsScalarTower.algebraMap_smul (Localization.Away r) (r ^ d) v, map_pow, smul_smul,
      pow_add, mul_assoc, mul_comm (_ ^ d), ← mul_pow, IsLocalization.Away.mul_invSelf,
      one_pow, mul_one]

private theorem image_comp {C : Type} [CommRing C] {t : C}
    (q : Localization.Away r →+* Localization.Away s) (g : B →+* C)
    (u : Localization.Away s →+* Localization.Away t)
    (hu : ∀ b, u (algebraMap B _ b) = algebraMap C _ (g b)) (P : Submodule A (Ambient A r n)) :
    coordinateImage (u.comp q) P = coordinateImage u (coordinateImage q P) := by
  apply le_antisymm
  · apply image_le_iff.mpr
    intro x hx
    exact Submodule.subset_span ⟨⟨_, Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩⟩, rfl⟩
  · let F : Ambient B s n →ₛₗ[g] Ambient C t n :=
      { toFun := fun v i ↦ u (v i)
        map_add' := fun x y ↦ funext fun i ↦ map_add u (x i) (y i)
        map_smul' := fun b x ↦ funext fun i ↦ by
          change u (b • x i) = g b • u (x i)
          rw [Algebra.smul_def, map_mul, hu, Algebra.smul_def] }
    apply image_le_iff.mpr
    change coordinateImage q P ≤ (coordinateImage (u.comp q) P).comap F
    exact image_le_iff.mpr fun x hx ↦ Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩

end BaseChange

open CategoryTheory
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
  (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B)
  (n : ℕ)

/-- Construct the original finite-projective lattice scalar-extension functor. -/
public def latticeScalarExtension (C : CoefficientData p k B pi) :
    ScalarExtension p k B pi n where
  map {R S} f L :=
    let P := coordinateSpan p k B pi f L
    have props : Module.Finite _ P ∧ Module.Projective (Integral p k B S) P ∧
        HasLocalRank _ _ n P ∧ Function.Bijective (localizationMap _ _ n P) := by
      exact image_properties _ _ (rationalMap_unit p k B pi f) (parameter_isRegular C S) L
    { module := P, finite := props.1, projective := props.2.1, rank := props.2.2.1,
      full := props.2.2.2, bounded := by
        obtain ⟨N, hN⟩ := L.bounded
        exact ⟨N, image_bounds _ _ (rationalMap_unit p k B pi f)
          (integralMap_coefficient p k B f pi) hN⟩ }
  image _ _ := rfl
  map_id R L := by
    apply MathlibExt.LinearAlgebra.LocalizedLattices.Lattice.ext
    change coordinateImage (rationalMap p k B pi (𝟙 R)) L.module = L.module
    rw [rationalMap_id]
    exact le_antisymm (image_le_iff.mpr fun _ hx ↦ hx)
      (fun x hx ↦ Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
  map_comp f g L := by
    apply MathlibExt.LinearAlgebra.LocalizedLattices.Lattice.ext
    exact (congrArg (fun u ↦ coordinateImage u L.module) (rationalMap_comp p k B pi f g)).trans
      (image_comp _ (integralMap p k B g) _ (rationalMap_unit p k B pi g) L.module)
  bounded f L N := by
    exact image_bounds _ _ (rationalMap_unit p k B pi f) (integralMap_coefficient p k B f pi)
  increasing _ L := by exact bounds_mono L

end WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry
