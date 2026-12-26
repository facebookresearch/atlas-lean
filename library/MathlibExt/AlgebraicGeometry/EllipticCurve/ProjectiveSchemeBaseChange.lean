/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeZeroSection
public import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeIntegral
public import MathlibExt.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import MathlibExt.AlgebraicGeometry.EllipticCurve.ChartAtInfinityFlat
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-!
# The projective Weierstrass scheme and base change

Let `W` be a Weierstrass curve over a commutative ring `R`, with projective scheme
`Proj S_W` (`WeierstrassCurve.ProjectiveScheme`), and let `S` be a commutative `R`-algebra, with
base change `W_S = W.baseChange S`. Mapping coefficients gives a graded ring map
`S_W → S_{W_S}`, hence a morphism `Proj S_{W_S} → Proj S_W`
(`WeierstrassCurve.projectiveSchemeMap`). We show that together with the structure morphism
`Proj S_{W_S} → Spec S` it identifies `Proj S_{W_S}` with the fibre product
`Proj S_W ×_{Spec R} Spec S`, compatibly with the zero sections and the affine charts.

The proof uses the local criterion `AlgebraicGeometry.Proj.isPullback_map_of_isPushout` on the
cover of `Proj S_W` by the two charts `D₊(Y)` and `D₊(Z)` (they cover, since `Z = 0` forces
`X³ = 0`): on these charts the degree `0` localizations are the coordinate rings `B_W` and `A_W`
(`awayYRingEquiv`, `awayZRingEquiv`), which are quotients of polynomial rings and visibly commute
with base change (`isPushout_coordinateRingAtInfinity`, `isPushout_affineCoordinateRing`).

## Main results

* `WeierstrassCurve.isPullback_projectiveSchemeMap`: the base change square is a pullback.
* `WeierstrassCurve.baseChangeIso`:
  `Proj S_{W_S} ≅ pullback W.projectiveSchemeToSpec (Spec.map (algebraMap R S))`.
* `WeierstrassCurve.zeroSection_baseChangeIso_hom`,
  `WeierstrassCurve.affineChart_baseChangeIso_hom`:
  compatibility with the zero section and the affine chart.
* `WeierstrassCurve.geometricallyIntegral_projectiveSchemeToSpec`: `Proj S_W → Spec R` is
  geometrically integral (hence geometrically irreducible and geometrically reduced), for any `R`.

## References

* Stacks Project, Tag 01N2 (Lemma 27.11.6), <https://stacks.math.columbia.edu/tag/01N2>:
  `Proj` commutes with base change; EGA II, Proposition 2.8.10, as cited there.
* Stacks Project, Tag 020H (Definition 33.9.1), <https://stacks.math.columbia.edu/tag/020H>:
  geometrically integral schemes over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization TensorProduct

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) (S : Type u) [CommRing S] [Algebra R S]

attribute [local instance] MvPolynomial.gradedAlgebra

section Graded

open MvPolynomial

/-- The homogeneous Weierstrass polynomial of `W_S = W.baseChange S` is the image of that of `W`
under `R[X, Y, Z] → S[X, Y, Z]`. -/
theorem baseChange_toProjective_polynomial :
    (W.baseChange S).toProjective.polynomial =
      MvPolynomial.map (algebraMap R S) W.toProjective.polynomial :=
  Projective.map_polynomial W.toProjective (algebraMap R S)

/-- The ring map `S_W → S_{W_S}` of homogeneous coordinate rings induced by `R → S`: the class of
`p ∈ R[X, Y, Z]` goes to the class of its image in `S[X, Y, Z]`. -/
noncomputable def homogeneousCoordinateRingMap :
    W.HomogeneousCoordinateRing →+* (W.baseChange S).HomogeneousCoordinateRing :=
  Ideal.quotientMap _ (MvPolynomial.map (algebraMap R S)) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      ← baseChange_toProjective_polynomial]
    exact Ideal.subset_span rfl)

/-- `S_W → S_{W_S}` sends the class of `p` to the class of the image of `p`. -/
theorem homogeneousCoordinateRingMap_mk (p : MvPolynomial (Fin 3) R) :
    W.homogeneousCoordinateRingMap S (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap R S) p) :=
  Ideal.quotientMap_mk

/-- `S_W → S_{W_S}` is compatible with the structure maps from `R` and `S`. -/
theorem homogeneousCoordinateRingMap_algebraMap (r : R) :
    W.homogeneousCoordinateRingMap S (algebraMap R _ r) =
      algebraMap S _ (algebraMap R S r) := by
  rw [show algebraMap R W.HomogeneousCoordinateRing r = Ideal.Quotient.mk _ (C r) from rfl,
    homogeneousCoordinateRingMap_mk, map_C]
  rfl

/-- The map `S_W → S_{W_S}` as a graded ring map (it preserves total degree). -/
noncomputable def projectiveGradingMap :
    W.projectiveGrading →+*ᵍ (W.baseChange S).projectiveGrading where
  toRingHom := W.homogeneousCoordinateRingMap S
  map_mem := by
    rintro n _ ⟨p, hp, rfl⟩
    refine ⟨MvPolynomial.map (algebraMap R S) p, ?_, ?_⟩
    · exact (mem_homogeneousSubmodule _ _).mpr
        (((mem_homogeneousSubmodule _ _).mp hp).map _)
    · exact (W.homogeneousCoordinateRingMap_mk S p).symm

/-- The underlying function of the graded map `S_W → S_{W_S}`. -/
theorem projectiveGradingMap_apply (x : W.HomogeneousCoordinateRing) :
    W.projectiveGradingMap S x = W.homogeneousCoordinateRingMap S x := rfl

/-- The graded map `S_W → S_{W_S}` sends each coordinate `X, Y, Z` to the same coordinate. -/
theorem projectiveGradingMap_projectiveCoordinate (i : Fin 3) :
    W.projectiveGradingMap S (W.projectiveCoordinate i) =
      (W.baseChange S).projectiveCoordinate i := by
  rw [projectiveGradingMap_apply, projectiveCoordinate, homogeneousCoordinateRingMap_mk, map_X]
  rfl

/-- The coordinates `X, Y, Z` lie in the irrelevant ideal of `S_W`. -/
theorem projectiveCoordinate_mem_irrelevant (i : Fin 3) :
    W.projectiveCoordinate i ∈ HomogeneousIdeal.irrelevant W.projectiveGrading := by
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne _ (W.projectiveCoordinate_mem i) one_ne_zero]

/-- The irrelevant ideal of `S_{W_S}` is contained in the ideal generated by the image of the
irrelevant ideal of `S_W` (both are generated by `X, Y, Z`), so `S_W → S_{W_S}` induces a morphism
`Proj S_{W_S} → Proj S_W` (`AlgebraicGeometry.Proj.map`). -/
theorem irrelevant_le_map_projectiveGradingMap :
    HomogeneousIdeal.irrelevant (W.baseChange S).projectiveGrading ≤
      HomogeneousIdeal.map (W.projectiveGradingMap S)
        (HomogeneousIdeal.irrelevant W.projectiveGrading) := by
  intro x hx
  have h : Ideal.span (Set.range (W.baseChange S).projectiveCoordinate) ≤
      (HomogeneousIdeal.map (W.projectiveGradingMap S)
        (HomogeneousIdeal.irrelevant W.projectiveGrading)).toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [HomogeneousIdeal.toIdeal_map, SetLike.mem_coe, ← projectiveGradingMap_projectiveCoordinate]
    exact Ideal.mem_map_of_mem _ (W.projectiveCoordinate_mem_irrelevant i)
  exact h ((W.baseChange S).irrelevant_le_span_coordinates hx)

end Graded

section Affine

open Polynomial

/-- The map `A_W → A_{W_S}` of affine coordinate rings induced by `R → S` (Mathlib's
`WeierstrassCurve.Affine.CoordinateRing.map`). -/
noncomputable abbrev affineCoordinateRingMap :
    W.toAffine.CoordinateRing →+* (W.baseChange S).toAffine.CoordinateRing :=
  Affine.CoordinateRing.map W.toAffine (algebraMap R S)

/-- `A_W → A_{W_S}` sends `x` to `x`. -/
theorem affineCoordinateRingMap_affineX :
    W.affineCoordinateRingMap S W.affineX = (W.baseChange S).affineX := by
  rw [affineCoordinateRingMap, Affine.CoordinateRing.map, affineX]
  erw [AdjoinRoot.lift_of]
  simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, Polynomial.map_X]
  rfl

/-- `A_W → A_{W_S}` sends `y` to `y`. -/
theorem affineCoordinateRingMap_affineY :
    W.affineCoordinateRingMap S W.affineY = (W.baseChange S).affineY := by
  rw [affineCoordinateRingMap, Affine.CoordinateRing.map, affineY]
  erw [AdjoinRoot.lift_root]
  rfl

/-- `A_W → A_{W_S}` is compatible with the structure maps from `R` and `S`. -/
theorem affineCoordinateRingMap_algebraMap (r : R) :
    W.affineCoordinateRingMap S (algebraMap R _ r) = algebraMap S _ (algebraMap R S r) := by
  rw [affineCoordinateRingMap, Affine.CoordinateRing.map,
    show algebraMap R W.toAffine.CoordinateRing r = AdjoinRoot.of _ (C r) from rfl]
  erw [AdjoinRoot.lift_of]
  simp
  rfl

private noncomputable abbrev incR :
    W.toAffine.CoordinateRing →+* S ⊗[R] W.toAffine.CoordinateRing :=
  Algebra.TensorProduct.includeRight.toRingHom

private theorem incL_algebraMap (r : R) :
    Algebra.TensorProduct.includeLeftRingHom (A := S) (B := W.toAffine.CoordinateRing)
      (algebraMap R S r) = W.incR S (algebraMap R _ r) := by
  simp

private theorem eval₂RingHom_comp_mapRingHom :
    (eval₂RingHom Algebra.TensorProduct.includeLeftRingHom
        ((1 : S) ⊗ₜ[R] W.affineX)).comp (mapRingHom (algebraMap R S)) =
      (W.incR S).comp (AdjoinRoot.of W.toAffine.polynomial) := by
  refine Polynomial.ringHom_ext (fun r => ?_) ?_
  · simp only [RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom, eval₂_C]
    exact W.incL_algebraMap S r
  · simp [affineX]

/-- The ring map `A_{W_S} → S ⊗[R] A_W` sending `s ∈ S` to `s ⊗ 1`, `x` to `1 ⊗ x` and `y` to
`1 ⊗ y`; it is used to prove `WeierstrassCurve.isPushout_affineCoordinateRing`. -/
noncomputable def affineCoordinateRingToTensor :
    (W.baseChange S).toAffine.CoordinateRing →+* S ⊗[R] W.toAffine.CoordinateRing :=
  AdjoinRoot.lift (eval₂RingHom Algebra.TensorProduct.includeLeftRingHom
    ((1 : S) ⊗ₜ[R] W.affineX)) ((1 : S) ⊗ₜ[R] W.affineY) (by
      change eval₂ _ _ (W.toAffine.map (algebraMap R S)).polynomial = 0
      rw [Affine.map_polynomial, eval₂_map, eval₂RingHom_comp_mapRingHom,
        show ((1 : S) ⊗ₜ[R] W.affineY) = W.incR S W.affineY from rfl, ← hom_eval₂]
      rw [affineY, AdjoinRoot.eval₂_root, map_zero])

/-- `A_{W_S} → S ⊗[R] A_W` sends `s ∈ S` to `s ⊗ 1`. -/
theorem affineCoordinateRingToTensor_algebraMap (t : S) :
    W.affineCoordinateRingToTensor S (algebraMap S _ t) = t ⊗ₜ[R] 1 := by
  rw [show algebraMap S (W.baseChange S).toAffine.CoordinateRing t = AdjoinRoot.of _ (C t) from rfl,
    affineCoordinateRingToTensor]
  erw [AdjoinRoot.lift_of]
  simp

/-- `A_{W_S} → S ⊗[R] A_W` sends `x` to `1 ⊗ x`. -/
theorem affineCoordinateRingToTensor_affineX :
    W.affineCoordinateRingToTensor S (W.baseChange S).affineX = 1 ⊗ₜ[R] W.affineX := by
  rw [affineX, affineCoordinateRingToTensor]
  erw [AdjoinRoot.lift_of]
  simp [affineX]

/-- `A_{W_S} → S ⊗[R] A_W` sends `y` to `1 ⊗ y`. -/
theorem affineCoordinateRingToTensor_affineY :
    W.affineCoordinateRingToTensor S (W.baseChange S).affineY = 1 ⊗ₜ[R] W.affineY := by
  rw [affineY, affineCoordinateRingToTensor]
  erw [AdjoinRoot.lift_root]

/-- **The affine coordinate ring commutes with base change.** Let `W` be a Weierstrass curve over
a commutative ring `R` and `S` a commutative `R`-algebra. The square of rings formed by
`R → S`, `R → A_W`, `S → A_{W_S}` and `A_W → A_{W_S}` is a pushout in `CommRingCat`, i.e.
`S ⊗[R] A_W ≅ A_{W_S}` with
`A_W = R[x, y] / (y² + a₁ x y + a₃ y - x³ - a₂ x² - a₄ x - a₆)`. -/
theorem isPushout_affineCoordinateRing :
    IsPushout (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (algebraMap R W.toAffine.CoordinateRing))
      (CommRingCat.ofHom (algebraMap S (W.baseChange S).toAffine.CoordinateRing))
      (CommRingCat.ofHom (W.affineCoordinateRingMap S)) := by
  refine CommRingCat.isPushout_of_inverse _ _ ?_ (W.affineCoordinateRingToTensor S) ?_ ?_ ?_
  · ext r
    exact (W.affineCoordinateRingMap_algebraMap S r).symm
  · exact RingHom.ext fun t => W.affineCoordinateRingToTensor_algebraMap S t
  · refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun r => ?_) ?_) ?_
    · simp only [RingHom.comp_apply]
      rw [show AdjoinRoot.of W.toAffine.polynomial (C r) = algebraMap R _ r from rfl,
        affineCoordinateRingMap_algebraMap, affineCoordinateRingToTensor_algebraMap]
      simp
    · simp only [RingHom.comp_apply]
      rw [show AdjoinRoot.of W.toAffine.polynomial X = W.affineX from rfl,
        affineCoordinateRingMap_affineX, affineCoordinateRingToTensor_affineX]
      rfl
    · simp only [RingHom.comp_apply]
      rw [show AdjoinRoot.root W.toAffine.polynomial = W.affineY from rfl,
        affineCoordinateRingMap_affineY, affineCoordinateRingToTensor_affineY]
      rfl
  · intro g hS hA
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun t => ?_) ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      exact RingHom.congr_fun hS t
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      have := RingHom.congr_fun hA W.affineX
      simp only [RingHom.comp_apply, affineCoordinateRingMap_affineX] at this
      exact this
    · simp only [RingHom.id_apply]
      have := RingHom.congr_fun hA W.affineY
      simp only [RingHom.comp_apply, affineCoordinateRingMap_affineY] at this
      exact this

end Affine

section Infinity

open MvPolynomial

/-- The map `B_W → B_{W_S}` of coordinate rings at infinity induced by `R → S`. -/
noncomputable def coordinateRingAtInfinityMap :
    W.CoordinateRingAtInfinity →+* (W.baseChange S).CoordinateRingAtInfinity :=
  Ideal.quotientMap _ (MvPolynomial.map (algebraMap R S)) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      ← baseChange_polynomialAtInfinity]
    exact Ideal.subset_span rfl)

/-- `B_W → B_{W_S}` sends the class of `p` to the class of the image of `p`. -/
theorem coordinateRingAtInfinityMap_mk (p : MvPolynomial (Fin 2) R) :
    W.coordinateRingAtInfinityMap S (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap R S) p) :=
  Ideal.quotientMap_mk

/-- The chart equivalence sends a left scalar tensor to the same scalar in the quotient. -/
private theorem tensorCoordinateRingAtInfinityEquiv_scalar (s : S) :
    W.tensorCoordinateRingAtInfinityEquiv S (s ⊗ₜ 1) =
      algebraMap S (W.baseChange S).CoordinateRingAtInfinity s := by
  change W.tensorCoordinateRingAtInfinityEquiv S
    (s ⊗ₜ[R] Ideal.Quotient.mk _ (1 : MvPolynomial (Fin 2) R)) = _
  rw [tensorCoordinateRingAtInfinityEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, Ideal.quotientEquivAlg_mk,
    MvPolynomial.algebraTensorAlgEquiv_tmul, map_one]
  simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rfl

/-- The isomorphism `S ⊗[R] B_W ≃ B_{W_S}` (`tensorCoordinateRingAtInfinityEquiv`) sends `1 ⊗ b`
to the image of `b`. -/
theorem tensorCoordinateRingAtInfinityEquiv_one_tmul (b : W.CoordinateRingAtInfinity) :
    W.tensorCoordinateRingAtInfinityEquiv S (1 ⊗ₜ b) = W.coordinateRingAtInfinityMap S b := by
  have h : ((W.tensorCoordinateRingAtInfinityEquiv S).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom).comp
        (Ideal.Quotient.mk (Ideal.span {W.polynomialAtInfinity})) =
      (W.coordinateRingAtInfinityMap S).comp (Ideal.Quotient.mk _) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, coordinateRingAtInfinityMap_mk, MvPolynomial.map_C]
      change W.tensorCoordinateRingAtInfinityEquiv S
        ((1 : S) ⊗ₜ[R] algebraMap R W.CoordinateRingAtInfinity r) = _
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
      exact W.tensorCoordinateRingAtInfinityEquiv_scalar S (algebraMap R S r)
    · fin_cases i
      · change W.tensorCoordinateRingAtInfinityEquiv S (1 ⊗ₜ W.zAtInfinity) =
          W.coordinateRingAtInfinityMap S W.zAtInfinity
        rw [tensorCoordinateRingAtInfinityEquiv_tmul_zAtInfinity, zAtInfinity, zAtInfinity,
          coordinateRingAtInfinityMap_mk, MvPolynomial.map_X]
      · change W.tensorCoordinateRingAtInfinityEquiv S (1 ⊗ₜ W.wAtInfinity) =
          W.coordinateRingAtInfinityMap S W.wAtInfinity
        rw [tensorCoordinateRingAtInfinityEquiv_tmul_wAtInfinity, wAtInfinity, wAtInfinity,
          coordinateRingAtInfinityMap_mk, MvPolynomial.map_X]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact RingHom.congr_fun h p

/-- **The coordinate ring at infinity commutes with base change.** Let `W` be a Weierstrass curve
over a commutative ring `R` and `S` a commutative `R`-algebra. The square of rings formed by
`R → S`, `R → B_W`, `S → B_{W_S}` and `B_W → B_{W_S}` is a pushout in `CommRingCat`, i.e.
`S ⊗[R] B_W ≅ B_{W_S}` with `B_W = R[z, w] / (h)`; the forward isomorphism is
`tensorCoordinateRingAtInfinityEquiv : S ⊗[R] B_W ≃ₐ[S] B_{W_S}`, and the proof uses its inverse
`B_{W_S} → S ⊗[R] B_W`. -/
theorem isPushout_coordinateRingAtInfinity :
    IsPushout (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (algebraMap R W.CoordinateRingAtInfinity))
      (CommRingCat.ofHom (algebraMap S (W.baseChange S).CoordinateRingAtInfinity))
      (CommRingCat.ofHom (W.coordinateRingAtInfinityMap S)) := by
  refine CommRingCat.isPushout_of_inverse _ _ ?_
    (W.tensorCoordinateRingAtInfinityEquiv S).symm.toRingEquiv.toRingHom ?_ ?_ ?_
  · ext r
    change _ = W.coordinateRingAtInfinityMap S (Ideal.Quotient.mk _ (MvPolynomial.C r))
    rw [coordinateRingAtInfinityMap_mk, MvPolynomial.map_C]
    rfl
  · refine RingHom.ext fun t => ?_
    change (W.tensorCoordinateRingAtInfinityEquiv S).symm
      (algebraMap S (W.baseChange S).CoordinateRingAtInfinity t) = t ⊗ₜ 1
    exact (AlgEquiv.symm_apply_eq _).mpr
      (W.tensorCoordinateRingAtInfinityEquiv_scalar S t).symm
  · refine RingHom.ext fun b => ?_
    change (W.tensorCoordinateRingAtInfinityEquiv S).symm (W.coordinateRingAtInfinityMap S b) =
      1 ⊗ₜ b
    rw [AlgEquiv.symm_apply_eq, tensorCoordinateRingAtInfinityEquiv_one_tmul]
  · intro g hS hA
    refine Ideal.Quotient.ringHom_ext (I := Ideal.span {(W.baseChange S).polynomialAtInfinity})
      (MvPolynomial.ringHom_ext (fun t => ?_) (fun i => ?_))
    · exact RingHom.congr_fun hS t
    · have := RingHom.congr_fun hA
        (Ideal.Quotient.mk (Ideal.span {W.polynomialAtInfinity}) (MvPolynomial.X i))
      simp only [RingHom.comp_apply, coordinateRingAtInfinityMap_mk, MvPolynomial.map_X] at this
      exact this

end Infinity

section Main

open MvPolynomial

/-- Dehomogenization at `Z` commutes with base change: `S_W → S_{W_S} → A_{W_S}` equals
`S_W → A_W → A_{W_S}`. -/
theorem dehomogenizeZ_comp_homogeneousCoordinateRingMap :
    (W.baseChange S).dehomogenizeZ.comp (W.homogeneousCoordinateRingMap S) =
      (W.affineCoordinateRingMap S).comp W.dehomogenizeZ := by
  refine Ideal.Quotient.ringHom_ext (I := Ideal.span {W.toProjective.polynomial})
    (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_))
  · simp only [RingHom.comp_apply]
    rw [homogeneousCoordinateRingMap_mk, dehomogenizeZ_mk, dehomogenizeZ_mk, map_C, aeval_C,
      aeval_C, affineCoordinateRingMap_algebraMap]
  · simp only [RingHom.comp_apply]
    rw [show Ideal.Quotient.mk (Ideal.span {W.toProjective.polynomial}) (X i) =
      W.projectiveCoordinate i from rfl, ← projectiveGradingMap_apply,
      projectiveGradingMap_projectiveCoordinate]
    fin_cases i
    · simp [dehomogenizeZ_coordinate_zero, affineCoordinateRingMap_affineX]
    · simp [dehomogenizeZ_coordinate_one, affineCoordinateRingMap_affineY]
    · simp [dehomogenizeZ_coordinate_two]

/-- Dehomogenization at `Y` commutes with base change: `S_W → S_{W_S} → B_{W_S}` equals
`S_W → B_W → B_{W_S}`. -/
theorem homogeneousToAtInfinity_comp_homogeneousCoordinateRingMap :
    (W.baseChange S).homogeneousToAtInfinity.toRingHom.comp (W.homogeneousCoordinateRingMap S) =
      (W.coordinateRingAtInfinityMap S).comp W.homogeneousToAtInfinity.toRingHom := by
  refine Ideal.Quotient.ringHom_ext (I := Ideal.span {W.toProjective.polynomial})
    (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_))
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [homogeneousCoordinateRingMap_mk, homogeneousToAtInfinity_mk, homogeneousToAtInfinity_mk,
      map_C, dehomogenizeY, dehomogenizeY, aeval_C, aeval_C,
      show algebraMap R W.CoordinateRingAtInfinity r = Ideal.Quotient.mk _ (C r) from rfl,
      coordinateRingAtInfinityMap_mk, map_C]
    rfl
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [homogeneousCoordinateRingMap_mk, homogeneousToAtInfinity_mk, homogeneousToAtInfinity_mk,
      map_X, dehomogenizeY, dehomogenizeY, aeval_X, aeval_X]
    fin_cases i
    · simp [zAtInfinity, coordinateRingAtInfinityMap_mk]
    · simp
    · simp [wAtInfinity, coordinateRingAtInfinityMap_mk]

/-- On the chart `Z ≠ 0`, the map `S_(Z) → (S_{W_S})_(Z)` induced by base change corresponds,
under `awayZRingEquiv`, to `A_W → A_{W_S}`. -/
theorem awayZRingEquiv_congr_map (x : W.AwayZ) :
    (W.baseChange S).awayZRingEquiv (Away.congr _ (W.projectiveGradingMap_projectiveCoordinate S 2)
      (Away.map (W.projectiveGradingMap S) (W.projectiveCoordinate 2) x)) =
      W.affineCoordinateRingMap S (W.awayZRingEquiv x) := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ W.projectiveCoordinate_two_mem x
  rw [Away.map_mk, Away.congr_mk]
  change (W.baseChange S).awayZToAffine (Away.mk _ (W.baseChange S).projectiveCoordinate_two_mem
    n _ _) = W.affineCoordinateRingMap S (W.awayZToAffine _)
  rw [awayZToAffine_mk, awayZToAffine_mk]
  exact RingHom.congr_fun (W.dehomogenizeZ_comp_homogeneousCoordinateRingMap S) a

/-- On the chart `Y ≠ 0`, the map `S_(Y) → (S_{W_S})_(Y)` induced by base change corresponds,
under `awayYRingEquiv`, to `B_W → B_{W_S}`. -/
theorem awayYRingEquiv_congr_map
    (x : Away W.projectiveGrading (W.projectiveCoordinate 1)) :
    (W.baseChange S).awayYRingEquiv (Away.congr _ (W.projectiveGradingMap_projectiveCoordinate S 1)
      (Away.map (W.projectiveGradingMap S) (W.projectiveCoordinate 1) x)) =
      W.coordinateRingAtInfinityMap S (W.awayYRingEquiv x) := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (W.projectiveCoordinate_mem 1) x
  rw [Away.map_mk, Away.congr_mk]
  erw [awayYRingEquiv_mk, awayYRingEquiv_mk]
  exact RingHom.congr_fun (W.homogeneousToAtInfinity_comp_homogeneousCoordinateRingMap S) a

/-- The degree `0` localization at `Z` commutes with base change: the square formed by
`R → S`, `R → S_(Z)`, `S_(Z) → (S_{W_S})_(Z)` and `S → (S_{W_S})_(Z)` is a pushout. -/
theorem isPushout_awayZ :
    IsPushout
      (CommRingCat.ofHom ((fromZeroRingHom W.projectiveGrading
        (Submonoid.powers (W.projectiveCoordinate 2))).comp (algebraMap R (W.projectiveGrading 0))))
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (Away.map (W.projectiveGradingMap S) (W.projectiveCoordinate 2)))
      (CommRingCat.ofHom ((fromZeroRingHom (W.baseChange S).projectiveGrading
        (Submonoid.powers (W.projectiveGradingMap S (W.projectiveCoordinate 2)))).comp
          (algebraMap S ((W.baseChange S).projectiveGrading 0)))) := by
  have h := W.projectiveGradingMap_projectiveCoordinate S 2
  refine Proj.isPushout_away_of_ringEquiv (W.projectiveGradingMap S) (W.affineCoordinateRingMap S)
    W.awayZRingEquiv ((Away.congr _ h).trans (W.baseChange S).awayZRingEquiv)
    (fun r => W.awayZRingEquiv_constZ r) (fun x => ?_) (fun t => ?_)
    (W.isPushout_affineCoordinateRing S).flip
  · exact W.awayZRingEquiv_congr_map S x
  · rw [RingEquiv.trans_apply, Away.congr_fromZeroRingHom]
    exact (W.baseChange S).awayZRingEquiv_constZ t

/-- The degree `0` localization at `Y` commutes with base change: the square formed by
`R → S`, `R → S_(Y)`, `S_(Y) → (S_{W_S})_(Y)` and `S → (S_{W_S})_(Y)` is a pushout. -/
theorem isPushout_awayY :
    IsPushout
      (CommRingCat.ofHom ((fromZeroRingHom W.projectiveGrading
        (Submonoid.powers (W.projectiveCoordinate 1))).comp (algebraMap R (W.projectiveGrading 0))))
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (Away.map (W.projectiveGradingMap S) (W.projectiveCoordinate 1)))
      (CommRingCat.ofHom ((fromZeroRingHom (W.baseChange S).projectiveGrading
        (Submonoid.powers (W.projectiveGradingMap S (W.projectiveCoordinate 1)))).comp
          (algebraMap S ((W.baseChange S).projectiveGrading 0)))) := by
  have h := W.projectiveGradingMap_projectiveCoordinate S 1
  refine Proj.isPushout_away_of_ringEquiv (W.projectiveGradingMap S)
    (W.coordinateRingAtInfinityMap S)
    W.awayYRingEquiv ((Away.congr _ h).trans (W.baseChange S).awayYRingEquiv)
    (fun r => W.awayYRingEquiv_algebraMap r) (fun x => ?_) (fun t => ?_)
    (W.isPushout_coordinateRingAtInfinity S).flip
  · exact W.awayYRingEquiv_congr_map S x
  · rw [RingEquiv.trans_apply, Away.congr_fromZeroRingHom]
    exact (W.baseChange S).awayYRingEquiv_algebraMap t

/-- **The base change morphism of projective Weierstrass schemes.** For a Weierstrass curve `W`
over `R` and an `R`-algebra `S`, this is the morphism `Proj S_{W_S} → Proj S_W` induced
(`AlgebraicGeometry.Proj.map`) by the graded ring map `S_W → S_{W_S}` mapping coefficients. -/
noncomputable def projectiveSchemeMap :
    (W.baseChange S).ProjectiveScheme ⟶ W.ProjectiveScheme :=
  Proj.map (W.projectiveGradingMap S) (W.irrelevant_le_map_projectiveGradingMap S)

/-- **The projective Weierstrass scheme commutes with base change.** Let `W` be a Weierstrass
curve over a commutative ring `R` and `S` a commutative `R`-algebra (in the same universe), with
`W_S = W.baseChange S`. Then the square
```
Proj S_{W_S} ──→ Proj S_W
     │                 │
  Spec S   ──────→  Spec R
```
formed by `projectiveSchemeMap`, the two structure morphisms and `Spec (R → S)` is a pullback
square of schemes. It is checked on the cover of `Proj S_W` by the charts `D₊(Y)` and `D₊(Z)`,
where it reduces to `S ⊗[R] B_W ≅ B_{W_S}` and `S ⊗[R] A_W ≅ A_{W_S}`.

Source: Stacks Project, Tag 01N2 (Lemma 27.11.6), <https://stacks.math.columbia.edu/tag/01N2>
(`Proj` commutes with base change `R → R'` for `B = R' ⊗_R A`, checked over the standard opens
`D₊(f)`) motivates the argument. This theorem does not identify `S ⊗[R] S_W` with `S_{W_S}` as
graded rings: it proves the square of schemes from the pushouts on the charts `D₊(Y)` and `D₊(Z)`
(`isPushout_awayY`, `isPushout_awayZ`); EGA II, Proposition 2.8.10, as cited by that tag. -/
theorem isPullback_projectiveSchemeMap :
    IsPullback (W.projectiveSchemeMap S) (W.baseChange S).projectiveSchemeToSpec
      W.projectiveSchemeToSpec (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  refine Proj.isPullback_map_of_isPushout (W.projectiveGradingMap S)
    (W.irrelevant_le_map_projectiveGradingMap S)
    ![W.projectiveCoordinate 1, W.projectiveCoordinate 2]
    (fun _ => 1) (fun i => ?_) (fun _ => one_pos) (fun x => ?_) (fun i => ?_)
  · fin_cases i
    · exact W.projectiveCoordinate_mem 1
    · exact W.projectiveCoordinate_mem 2
  · by_cases hx : x ∈ Proj.basicOpen W.projectiveGrading (W.projectiveCoordinate 2)
    · exact ⟨1, hx⟩
    · exact ⟨0, W.mem_basicOpen_one_of_notMem_basicOpen_two x hx⟩
  · fin_cases i
    · exact W.isPushout_awayY S
    · exact W.isPushout_awayZ S

/-- For a Weierstrass curve `W` over a commutative ring `R`, a commutative `R`-algebra `S` and
`i : Fin 3`: the chart `D₊(x_i) → Proj S_{W_S}` followed by `projectiveSchemeMap` is `Spec` of
`Away.congr`, then `Spec` of `Away.map` for `S_W → S_{W_S}`, then the chart `D₊(x_i) → Proj S_W`. -/
private theorem awayι_projectiveSchemeMap (i : Fin 3) :
    Proj.awayι (W.baseChange S).projectiveGrading ((W.baseChange S).projectiveCoordinate i)
      ((W.baseChange S).projectiveCoordinate_mem i) Nat.one_pos ≫ W.projectiveSchemeMap S =
      Spec.map (CommRingCat.ofHom
        (Away.congr _ (W.projectiveGradingMap_projectiveCoordinate S i)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Away.map (W.projectiveGradingMap S) (W.projectiveCoordinate i))) ≫
      Proj.awayι W.projectiveGrading (W.projectiveCoordinate i) (W.projectiveCoordinate_mem i)
        Nat.one_pos := by
  rw [Proj.awayι_congr _ (W.projectiveGradingMap_projectiveCoordinate S i)
      ((W.projectiveGradingMap S).map_mem (W.projectiveCoordinate_mem i)) Nat.one_pos,
    Category.assoc, projectiveSchemeMap, Proj.awayι_comp_map]

/-- **Base change and the affine chart.** The affine chart of `W_S` followed by
`projectiveSchemeMap` equals `Spec (A_W → A_{W_S})` followed by the affine chart of `W`. -/
theorem affineChart_projectiveSchemeMap :
    (W.baseChange S).affineChart ≫ W.projectiveSchemeMap S =
      Spec.map (CommRingCat.ofHom (W.affineCoordinateRingMap S)) ≫ W.affineChart := by
  simp only [affineChart, Category.assoc, awayι_projectiveSchemeMap, ← Spec.map_comp_assoc]
  refine congrArg (· ≫ _) (congrArg Spec.map ?_)
  ext x
  exact W.awayZRingEquiv_congr_map S x

/-- Evaluation at the point at infinity commutes with base change. -/
theorem evalAtInfinity_coordinateRingAtInfinityMap (b : W.CoordinateRingAtInfinity) :
    (W.baseChange S).evalAtInfinity (W.coordinateRingAtInfinityMap S b) =
      algebraMap R S (W.evalAtInfinity b) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [coordinateRingAtInfinityMap_mk, evalAtInfinity_mk, evalAtInfinity_mk]
  simp [constantCoeff_map]

/-- **Base change and the zero section.** The zero section of `W_S` followed by
`projectiveSchemeMap` equals `Spec (R → S)` followed by the zero section of `W`. -/
theorem zeroSection_projectiveSchemeMap :
    (W.baseChange S).zeroSection ≫ W.projectiveSchemeMap S =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ W.zeroSection := by
  simp only [zeroSection, chartAtInfinity, Category.assoc, awayι_projectiveSchemeMap,
    ← Spec.map_comp_assoc]
  refine congrArg (· ≫ _) (congrArg Spec.map ?_)
  ext x
  simp [awayYRingEquiv_congr_map, evalAtInfinity_coordinateRingAtInfinityMap]

/-- **The base change isomorphism.** For a Weierstrass curve `W` over `R` and an `R`-algebra `S`,
the isomorphism `Proj S_{W_S} ≅ Proj S_W ×_{Spec R} Spec S` given by `projectiveSchemeMap` and the
structure morphism of `W_S` (`isPullback_projectiveSchemeMap`). Its components are
`baseChangeIso_hom_fst` and `baseChangeIso_hom_snd`; it is compatible with the zero sections
(`zeroSection_baseChangeIso_hom`) and the affine charts (`affineChart_baseChangeIso_hom`).
For a discrete valuation ring `R` with fraction field `K`, the case `S = K` identifies the generic
fibre of `Proj S_W → Spec R` with `Proj S_{W_K}`.

Source: Stacks Project, Tag 01N2 (Lemma 27.11.6), <https://stacks.math.columbia.edu/tag/01N2>. -/
noncomputable def baseChangeIso :
    (W.baseChange S).ProjectiveScheme ≅
      pullback W.projectiveSchemeToSpec (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (W.isPullback_projectiveSchemeMap S).isoPullback

/-- The first component of the base change isomorphism is `projectiveSchemeMap`. -/
@[reassoc (attr := simp)]
theorem baseChangeIso_hom_fst :
    (W.baseChangeIso S).hom ≫ pullback.fst _ _ = W.projectiveSchemeMap S :=
  (W.isPullback_projectiveSchemeMap S).isoPullback_hom_fst

/-- The second component of the base change isomorphism is the structure morphism of `W_S`. -/
@[reassoc (attr := simp)]
theorem baseChangeIso_hom_snd :
    (W.baseChangeIso S).hom ≫ pullback.snd _ _ = (W.baseChange S).projectiveSchemeToSpec :=
  (W.isPullback_projectiveSchemeMap S).isoPullback_hom_snd

/-- **The base change isomorphism respects the zero sections.** Under
`Proj S_{W_S} ≅ Proj S_W ×_{Spec R} Spec S`, the zero section of `W_S` corresponds to the section
`(Spec (R → S) ≫ zeroSection W, 𝟙)` of the fibre product. -/
theorem zeroSection_baseChangeIso_hom :
    (W.baseChange S).zeroSection ≫ (W.baseChangeIso S).hom =
      pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ W.zeroSection) (𝟙 _)
        (by rw [Category.assoc, zeroSection_projectiveSchemeToSpec, Category.comp_id,
          Category.id_comp]) := by
  ext1 <;> simp [zeroSection_projectiveSchemeMap, zeroSection_projectiveSchemeToSpec]

/-- **The base change isomorphism respects the affine charts.** Under
`Proj S_{W_S} ≅ Proj S_W ×_{Spec R} Spec S`, the affine chart `Spec A_{W_S} → Proj S_{W_S}`
corresponds to `(Spec (A_W → A_{W_S}) ≫ affineChart W, Spec (S → A_{W_S}))`. -/
theorem affineChart_baseChangeIso_hom :
    (W.baseChange S).affineChart ≫ (W.baseChangeIso S).hom =
      pullback.lift (Spec.map (CommRingCat.ofHom (W.affineCoordinateRingMap S)) ≫ W.affineChart)
        (Spec.map (CommRingCat.ofHom (algebraMap S (W.baseChange S).toAffine.CoordinateRing)))
        (by rw [Category.assoc, affineChart_projectiveSchemeToSpec, ← Spec.map_comp,
          ← Spec.map_comp]
            congr 1
            ext r
            exact W.affineCoordinateRingMap_algebraMap S r) := by
  ext1 <;> simp [affineChart_projectiveSchemeMap, affineChart_projectiveSchemeToSpec]

/-- **The projective Weierstrass curve is geometrically integral.** For a Weierstrass curve `W`
(of any discriminant) over any commutative ring `R`, the structure morphism
`Proj S_W → Spec R` is geometrically integral (Mathlib's `GeometricallyIntegral`): for every
field `K` and every morphism `Spec K → Spec R`, the fibre product is an integral scheme. Indeed
the fibre product is `Proj S_{W_K}` (`baseChangeIso`), which is integral
(`isIntegral_projectiveScheme_of_field`). Over a field `F` this is geometric integrality of the
`F`-scheme `Proj S_W` in the sense of Stacks Project, Tag 020H (Definition 33.9.1),
<https://stacks.math.columbia.edu/tag/020H>; geometric irreducibility and geometric reducedness
follow (`geometricallyIrreducible_projectiveSchemeToSpec`,
`geometricallyReduced_projectiveSchemeToSpec`). -/
instance geometricallyIntegral_projectiveSchemeToSpec :
    GeometricallyIntegral W.projectiveSchemeToSpec := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro K _ _ Y fst snd h
  let e : Y ≅ (W.baseChange K).ProjectiveScheme := h.isoPullback ≪≫ (W.baseChangeIso K).symm
  have : Nonempty Y := Nonempty.map e.inv.base inferInstance
  exact isIntegral_of_isOpenImmersion e.hom

/-- **Geometric irreducibility.** For a Weierstrass curve `W` over any commutative ring `R`, the
structure morphism `Proj S_W → Spec R` is geometrically irreducible: all its fibres over field
points `Spec K → Spec R` are irreducible. -/
theorem geometricallyIrreducible_projectiveSchemeToSpec :
    GeometricallyIrreducible W.projectiveSchemeToSpec :=
  inferInstance

/-- **Geometric reducedness.** For a Weierstrass curve `W` over any commutative ring `R`, the
structure morphism `Proj S_W → Spec R` is geometrically reduced: all its fibres over field
points `Spec K → Spec R` are reduced. -/
theorem geometricallyReduced_projectiveSchemeToSpec :
    GeometricallyReduced W.projectiveSchemeToSpec :=
  inferInstance

end Main

end WeierstrassCurve
