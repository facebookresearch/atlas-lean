/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittLatticeFamilies
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.WittVector.Complete

/-!
# Base change of Witt lattices

A map of perfect `𝔽_p`-algebras `R → S` sends a Witt lattice to the `W(S)`-span of its
coordinatewise images. This operation respects identities and composition and preserves each
bound `N` on the lattice.

## References

- [B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*
  (Theorem 1.1)][BhattScholzeWittGrassmannian].
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.WittLatticeGrassmannian

open CategoryTheory MathlibExt.AlgebraicGeometry.WittLatticeFamilies
open MathlibExt.LinearAlgebra.LocalizedLattices
open scoped TensorProduct

section ScalarExtension

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {a : A} {b : B} {n : ℕ}

-- A flat module embeds in its scalar extension along an injective ring map.
private lemma injective_of_local_baseChange {B D M V : Type} [CommSemiring B] [CommSemiring D]
    [Algebra B D] [FaithfulSMul B D] [AddCommMonoid M] [Module B M] [Module.Flat B M]
    [AddCommMonoid V] [Module B V] [Module D V] [IsScalarTower B D V]
    {g : M →ₗ[B] V} (hg : IsBaseChange D g) : Function.Injective g := by
  intro x y h
  apply Module.Flat.tensorProduct_mk_injective B M D
  change (1 : D) ⊗ₜ[B] x = 1 ⊗ₜ[B] y
  rw [← hg.equiv_symm_apply, ← hg.equiv_symm_apply, h]

private lemma rank_of_tensor_equiv (L : Lattice A a n) {P : Submodule B (Ambient B b n)}
    (e : B ⊗[A] L.module ≃ₗ[B] P) : HasLocalRank B b n P := by
  have fin := Module.Finite.equiv e
  have proj := Module.Projective.of_equiv' e
  intro y
  refine ⟨Module.free_of_flat_of_isLocalRing, ?_⟩
  rw [← Module.rankAtStalk_eq_finrank_tensorProduct, ← Module.rankAtStalk_eq_of_equiv e,
    Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_tensorProduct]
  exact (L.rank _).2

-- Factor the map on rational coordinates through the integral tensor product, then identify its
-- image with that tensor product before transferring the lattice properties.
private lemma span_properties {D M V : Type} [CommRing D] [Algebra A D] [Algebra B D]
    [IsScalarTower A B D] [FaithfulSMul B D] [AddCommGroup M] [Module A M] [Module.Flat A M]
    [AddCommGroup V] [Module A V] [Module B V] [Module D V] [IsScalarTower A B V]
    [IsScalarTower A D V] [IsScalarTower B D V]
    (q : M →ₗ[A] V) (hq : IsBaseChange D q) (P : Submodule B V)
    (hP : Submodule.span B (LinearMap.range q) = P) :
    Nonempty (B ⊗[A] M ≃ₗ[B] P) ∧ IsBaseChange D P.subtype := by
  let g := q.liftBaseChange B
  have hg : IsBaseChange D g := by
    apply (TensorProduct.isBaseChange A M B).of_comp
    have hcomp : (g.restrictScalars A).comp (TensorProduct.mk A B M 1) = q :=
      LinearMap.ext fun x ↦ q.liftBaseChange_one_tmul B x
    rwa [hcomp]
  let e := LinearEquiv.ofInjective g (injective_of_local_baseChange hg) ≪≫ₗ
    LinearEquiv.ofEq _ _ ((q.range_liftBaseChange B).trans hP)
  exact ⟨⟨e⟩, (IsBaseChange.iff_of_equiv_comm e (LinearEquiv.refl D V) rfl).mp hg⟩

private lemma scaled_standard_span (A : Type) [CommRing A] (a : A) (n : ℕ)
    (u : FractionRing A a) : (standard A a n).map (scale A a n u) =
      Submodule.span A (Set.range fun i : Fin n ↦ Pi.single i u) := by
  let F := (scale A a n u).comp (standardMap A a n)
  change (LinearMap.range (standardMap A a n)).map (scale A a n u) = _
  rw [← LinearMap.range_comp]
  change LinearMap.range F = _
  rw [← Submodule.map_top, ← (Pi.basisFun A (Fin n)).span_eq, Submodule.map_span,
    ← Set.range_comp']
  congr 2
  funext i j
  change u * algebraMap A _ (Pi.basisFun A (Fin n) i j) = (Pi.single i u : Fin n → _) j
  by_cases h : j = i <;> simp [Pi.basisFun_apply, h]

private lemma coordinate_properties {C D : Type} [CommRing C] [CommRing D]
    [Algebra A C] [Algebra B D] [FaithfulSMul B D] (v : C →+* D)
    (hv : ∀ a : A, v (algebraMap A C a) = algebraMap B D (algebraMap A B a))
    (M : Submodule A (Fin n → C)) [Module.Flat A M] (hM : IsBaseChange C M.subtype)
    (P : Submodule B (Fin n → D))
    (hP : Submodule.span B ((fun (x : Fin n → C) i ↦ v (x i)) '' (M : Set _)) = P) :
    Nonempty (B ⊗[A] M ≃ₗ[B] P) ∧ IsBaseChange D P.subtype := by
  let algCD : Algebra C D := v.toAlgebra
  let algAD : Algebra A D := Algebra.compHom D (algebraMap A B)
  have viaB : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq' rfl
  have viaC : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq fun x ↦ (hv x).symm
  let F := (Algebra.linearMap C D).compLeft (Fin n)
  let q := (F.restrictScalars A).comp M.subtype
  have hq : IsBaseChange D q := hM.comp ((IsBaseChange.linearMap C D).finitePow (Fin n))
  apply span_properties q hq P
  refine Eq.trans (congrArg (Submodule.span B) ?_) hP
  ext y
  exact ⟨fun ⟨x, he⟩ ↦ ⟨x.val, x.property, he⟩, fun ⟨x, hx, he⟩ ↦ ⟨⟨x, hx⟩, he⟩⟩

end ScalarExtension

variable {p : ℕ} [Fact p.Prime] {R S T : PerfectAlgebra p} {n : ℕ}

private abbrev W (R : PerfectAlgebra p) := WittVector p R.obj
private abbrev K (R : PerfectAlgebra p) := Localization.Away (p : W R)
private abbrev wMap (f : R ⟶ S) : W R →+* W S := WittVector.map f.hom.hom.toRingHom

private lemma faithful_localization (S : PerfectAlgebra p) : FaithfulSMul (W S) (K S) := by
  apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
  apply IsLocalization.injective (M := Submonoid.powers (p : W S)) (K S)
  apply Submonoid.powers_le.mpr
  apply mem_nonZeroDivisors_iff_right.mpr
  intro w hw
  rcases subsingleton_or_nontrivial S.obj with h | h
  · ext i
    exact Subsingleton.elim _ _
  · have charS : CharP S.obj p := (Algebra.charP_iff (ZMod p) S.obj p).mp inferInstance
    have perfectS : PerfectRing S.obj p := ⟨S.property⟩
    exact WittVector.eq_zero_of_p_mul_eq_zero w hw

private def coords (f : R ⟶ S) (n : ℕ) : (Fin n → K R) →ₛₗ[wMap f] (Fin n → K S) where
  toFun x i := fractionMap p f (x i)
  map_add' x y := funext fun i ↦ map_add _ _ _
  map_smul' a x := by
    funext i
    change fractionMap p f (a • x i) = wMap f a • fractionMap p f (x i)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, fractionMap, Localization.awayLift,
      IsLocalization.Away.lift_eq]
    rfl

private def imageSpan (f : R ⟶ S) (P : Submodule (W R) (Fin n → K R)) :=
  Submodule.span (W S) (coords f n '' (P : Set _))

private lemma imageSpan_eq (f : R ⟶ S) (L : WittLattice p R n) :
    imageSpan f L.module = coordinateSpan p f L := by
  apply congrArg (Submodule.span (W S))
  ext v
  exact ⟨fun ⟨x, hx, he⟩ ↦ ⟨⟨x, hx⟩, he.symm⟩, fun ⟨x, he⟩ ↦ ⟨x.val, x.property, he.symm⟩⟩

private lemma imageSpan_span (f : R ⟶ S) (s : Set (Fin n → K R)) :
    imageSpan f (Submodule.span (W R) s) = Submodule.span (W S) (coords f n '' s) :=
  le_antisymm (Submodule.span_le.mpr (Submodule.image_span_subset_span _ _))
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))

private lemma imageSpan_scaled (f : R ⟶ S) (u : K R) :
    imageSpan f ((standard (W R) p n).map (scale _ _ n u)) =
      (standard (W S) p n).map (scale _ _ n (fractionMap p f u)) := by
  rw [scaled_standard_span, scaled_standard_span, imageSpan_span, ← Set.range_comp']
  congr 2
  funext i j
  change fractionMap p f ((Pi.single i u : Fin n → K R) j) =
    (Pi.single i (fractionMap p f u) : Fin n → K S) j
  by_cases h : j = i <;> simp [h]

private lemma imageSpan_bounds (f : R ⟶ S) (L : WittLattice p R n) (N : ℕ)
    (h : IsBoundedBy _ _ _ L N) :
    lower (W S) p n N ≤ imageSpan f L.module ∧ imageSpan f L.module ≤ upper (W S) p n N := by
  have mono : Monotone (imageSpan (n := n) f) := fun _ _ hle ↦
    Submodule.span_mono (Set.image_mono hle)
  have hi : fractionMap p f (IsLocalization.Away.invSelf (p : W R)) =
      IsLocalization.Away.invSelf (p : W S) := by
    apply left_inv_eq_right_inv _ (IsLocalization.Away.mul_invSelf _)
    have hp : fractionMap p f (algebraMap (W R) (K R) p) = algebraMap (W S) (K S) p := by
      simp only [map_natCast]
    rw [mul_comm, ← hp, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  constructor
  · simpa only [lower, imageSpan_scaled, map_pow, map_natCast] using mono h.1
  · simpa only [upper, imageSpan_scaled, map_pow, hi] using mono h.2

private lemma coordinateSpan_properties (f : R ⟶ S) (L : WittLattice p R n) :
    let P := coordinateSpan p f L
    Module.Finite (W S) P ∧ Module.Projective (W S) P ∧ HasLocalRank (W S) p n P ∧
      Function.Bijective (localizationMap (W S) p n P) := by
  dsimp only
  rw [← imageSpan_eq]
  let algW : Algebra (W R) (W S) := (wMap f).toAlgebra
  have faithful := faithful_localization S
  have hL : IsBaseChange (K R) L.module.subtype :=
    IsBaseChange.of_equiv (LinearEquiv.ofBijective _ L.full) fun x ↦ by simp [localizationMap]
  have hP := coordinate_properties (B := W S) (fractionMap p f) (fun x ↦ by
    unfold fractionMap Localization.awayLift
    apply IsLocalization.Away.lift_eq) L.module hL (imageSpan f L.module) rfl
  let e := hP.1.some
  have fin := Module.Finite.equiv e
  have proj := Module.Projective.of_equiv' e
  exact ⟨fin, proj, rank_of_tensor_equiv L e, hP.2.equiv.bijective⟩

private lemma fractionMap_id (R : PerfectAlgebra p) : fractionMap p (𝟙 R) = RingHom.id (K R) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : W R))
  ext1 x
  simp only [RingHom.comp_apply, fractionMap, Localization.awayLift, IsLocalization.Away.lift_eq]
  change algebraMap (W R) (K R) (WittVector.map (RingHom.id R.obj) x) = algebraMap (W R) (K R) x
  rw [WittVector.map_id, RingHom.id_apply]

private lemma fractionMap_comp (f : R ⟶ S) (g : S ⟶ T) :
    fractionMap p (f ≫ g) = (fractionMap p g).comp (fractionMap p f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : W R))
  ext1 x
  simp only [RingHom.comp_apply, fractionMap, Localization.awayLift, IsLocalization.Away.lift_eq]
  rfl

/-- Base change of Witt lattices (functoriality of the lattice description in Bhatt–Scholze,
Theorem 1.1): for a prime $p$ and $n ∈ ℕ$, an operation (`BaseChange`) that sends a map $f : R → S$
of perfect $𝔽_p$-algebras and a Witt lattice $L ⊆ W(R)[1/p]^n$ to a Witt lattice over $S$ whose
module is the $W(S)$-span of the coordinatewise images of $L$, compatibly with identities and
composition, and preserving every bound $p^N W^n ⊆ L ⊆ p^{-N} W^n$. -/
@[instance_reducible]
public def wittLatticeBaseChange (p : ℕ) [Fact p.Prime] (n : ℕ) : BaseChange p n where
  map f L :=
    { module := coordinateSpan p f L
      finite := by exact (coordinateSpan_properties f L).1
      projective := by exact (coordinateSpan_properties f L).2.1
      rank := by exact (coordinateSpan_properties f L).2.2.1
      full := by exact (coordinateSpan_properties f L).2.2.2
      bounded := by
        rw [← imageSpan_eq]
        exact L.bounded.imp fun N hN ↦ imageSpan_bounds f L N hN }
  image _ _ := rfl
  map_id {R} L := by
    apply MathlibExt.LinearAlgebra.LocalizedLattices.Lattice.ext
    change coordinateSpan p (𝟙 R) L = L.module
    rw [← imageSpan_eq]
    change Submodule.span (W R) (coords (𝟙 R) n '' (L.module : Set _)) = L.module
    have hid : ⇑(coords (𝟙 R) n) = id := by
      funext x i
      exact DFunLike.congr_fun (fractionMap_id R) (x i)
    rw [hid, Set.image_id, Submodule.span_eq]
  map_comp f g L := by
    apply MathlibExt.LinearAlgebra.LocalizedLattices.Lattice.ext
    change coordinateSpan p (f ≫ g) L = coordinateSpan p g _
    rw [← imageSpan_eq, ← imageSpan_eq]
    change imageSpan (f ≫ g) L.module = imageSpan g (coordinateSpan p f L)
    rw [← imageSpan_eq f L]
    change imageSpan (f ≫ g) L.module = imageSpan g (Submodule.span _ _)
    rw [imageSpan_span, Set.image_image]
    have hcomp : ⇑(coords (f ≫ g) n) = fun v ↦ coords g n (coords f n v) := by
      funext v i
      exact DFunLike.congr_fun (fractionMap_comp f g) (v i)
    simp only [imageSpan, hcomp]
  bounded f L N h := by
    change lower _ _ _ _ ≤ coordinateSpan p f L ∧ coordinateSpan p f L ≤ upper _ _ _ _
    rw [← imageSpan_eq]
    exact imageSpan_bounds f L N h

end WantedExt.AlgebraicGeometry.WittLatticeGrassmannian
