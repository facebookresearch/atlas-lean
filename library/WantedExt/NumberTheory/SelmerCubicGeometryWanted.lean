/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassSingularPoints
public import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeChartAtInfinity
public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import MathlibExt.AlgebraicGeometry.GroupTorsorGeometry
public import MathlibExt.AlgebraicGeometry.EllipticCurve.RationalEnd
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace MetaMathlibExt

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj AlgebraicGeometry
open MvPolynomial HomogeneousLocalization
open MathlibExt.AlgebraicGeometry.ProjectiveSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.GroupTorsorGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

def diagonalCubicPolynomial (R : Type*) [CommRing R] (a b c : R) :
    MvPolynomial (Fin 3) R := C a * X 0 ^ 3 + C b * X 1 ^ 3 + C c * X 2 ^ 3

theorem diagonalCubicPolynomial_homogeneous (R : Type*) [CommRing R] (a b c : R) :
    (diagonalCubicPolynomial R a b c).IsHomogeneous 3 :=
  (((isHomogeneous_X_pow 0 3).C_mul a).add
    ((isHomogeneous_X_pow 1 3).C_mul b)).add ((isHomogeneous_X_pow 2 3).C_mul c)

theorem diagonalCubicIdeal_homogeneous (R : Type*) [CommRing R] (a b c : R) :
    (Ideal.span {diagonalCubicPolynomial R a b c}).IsHomogeneous
      (homogeneousSubmodule (Fin 3) R) :=
  Ideal.homogeneous_span _ _ fun _ hx =>
    Set.mem_singleton_iff.mp hx ▸
      ⟨3, (mem_homogeneousSubmodule _ _).mpr (diagonalCubicPolynomial_homogeneous R a b c)⟩

abbrev diagonalCubicRing (R : Type*) [CommRing R] (a b c : R) :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span {diagonalCubicPolynomial R a b c}

abbrev diagonalCubicGrading (R : Type*) [CommRing R] (a b c : R) :=
  Ideal.quotientGrading (homogeneousSubmodule (Fin 3) R)
    (Ideal.span {diagonalCubicPolynomial R a b c})

instance diagonalCubicGrading_instance (R : Type*) [CommRing R] (a b c : R) :
    GradedAlgebra (diagonalCubicGrading R a b c) :=
  (diagonalCubicIdeal_homogeneous R a b c).gradedAlgebra

abbrev diagonalCubic (R : Type*) [CommRing R] (a b c : R) : Over (Spec (.of R)) :=
  Over.mk (projToSpec (diagonalCubicGrading R a b c))

abbrev selmerCubic (R : Type*) [CommRing R] := diagonalCubic R 3 4 5
abbrev selmerJacobianCubic := diagonalCubic ℚ 1 1 60

def selmerShortWeierstrass (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 0, 0, 0, -1555200⟩

def selmerMinimalWeierstrass (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 0, 0, 0, -24300⟩

abbrev selmerJacobian :=
  Over.mk (selmerShortWeierstrass ℚ).projectiveSchemeToSpec

abbrev diagonalCubicClass (R : Type*) [CommRing R] (a b c : R)
    (f : MvPolynomial (Fin 3) R) : diagonalCubicRing R a b c :=
  Ideal.Quotient.mk _ f

theorem diagonalCubicClass_mem (R : Type*) [CommRing R] (a b c : R) (n : ℕ)
    (f : MvPolynomial (Fin 3) R) (hf : f.IsHomogeneous n) :
    diagonalCubicClass R a b c f ∈ diagonalCubicGrading R a b c n :=
  Submodule.mem_map_of_mem ((mem_homogeneousSubmodule _ _).mpr hf)

abbrev diagonalOpen (R : Type*) [CommRing R] (a b c : R)
    (f : MvPolynomial (Fin 3) R) :=
  Proj.basicOpen (diagonalCubicGrading R a b c) (diagonalCubicClass R a b c f)

def diagonalFraction (R : Type*) [CommRing R] (a b c : R) (d : ℕ)
    (f : MvPolynomial (Fin 3) R) (hf : f.IsHomogeneous d) (n : ℕ)
    (g : MvPolynomial (Fin 3) R) (hg : g.IsHomogeneous (n • d)) :
    Γ((diagonalCubic R a b c).left, diagonalOpen R a b c f) :=
  (Proj.awayToSection (diagonalCubicGrading R a b c)
    (diagonalCubicClass R a b c f)).hom
      (Away.mk (diagonalCubicGrading R a b c) (diagonalCubicClass_mem R a b c d f hf) n
        (diagonalCubicClass R a b c g) (diagonalCubicClass_mem R a b c (n • d) g hg))

def selmerProduct : MvPolynomial (Fin 3) ℚ := X 0 * X 1 * X 2

def selmerPairSum : MvPolynomial (Fin 3) ℚ :=
  (3 * X 0 ^ 3) * (4 * X 1 ^ 3) + (4 * X 1 ^ 3) * (5 * X 2 ^ 3) +
    (5 * X 2 ^ 3) * (3 * X 0 ^ 3)

def selmerDifferenceProduct : MvPolynomial (Fin 3) ℚ :=
  -((3 * X 0 ^ 3 - 4 * X 1 ^ 3) * (4 * X 1 ^ 3 - 5 * X 2 ^ 3) *
    (5 * X 2 ^ 3 - 3 * X 0 ^ 3))

theorem selmerProduct_homogeneous : selmerProduct.IsHomogeneous 3 := by
  exact ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)).mul (isHomogeneous_X ℚ 2)

theorem scaledCube_homogeneous (a : ℚ) (i : Fin 3) :
    (C a * X i ^ 3).IsHomogeneous 3 := (isHomogeneous_X_pow i 3).C_mul a

theorem selmerCoverNumeratorU_homogeneous :
    (-4 * selmerPairSum).IsHomogeneous (2 • 3) := by
  have h3 := scaledCube_homogeneous (3 : ℚ) 0
  have h4 := scaledCube_homogeneous (4 : ℚ) 1
  have h5 := scaledCube_homogeneous (5 : ℚ) 2
  simpa [selmerPairSum, map_ofNat] using (((h3.mul h4).add (h4.mul h5)).add (h5.mul h3)).C_mul (-4)

theorem selmerCoverNumeratorV_homogeneous :
    (4 * selmerDifferenceProduct).IsHomogeneous (3 • 3) := by
  have h3 := scaledCube_homogeneous (3 : ℚ) 0
  have h4 := scaledCube_homogeneous (4 : ℚ) 1
  have h5 := scaledCube_homogeneous (5 : ℚ) 2
  simpa [selmerDifferenceProduct, map_ofNat] using
    (((h3.sub h4).mul (h4.sub h5)).mul (h5.sub h3)).neg.C_mul 4

abbrev selmerCoverOpen := diagonalOpen ℚ 3 4 5 selmerProduct

def selmerCoverU := diagonalFraction ℚ 3 4 5 3 selmerProduct
  selmerProduct_homogeneous 2 (-4 * selmerPairSum) selmerCoverNumeratorU_homogeneous

def selmerCoverV := diagonalFraction ℚ 3 4 5 3 selmerProduct
  selmerProduct_homogeneous 3 (4 * selmerDifferenceProduct) selmerCoverNumeratorV_homogeneous

theorem linearSum_homogeneous : (X 0 + X 1 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 1 :=
  (isHomogeneous_X ℚ 0).add (isHomogeneous_X ℚ 1)

theorem jacobianNumeratorU_homogeneous :
    (-720 * X 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous (1 • 1) := by
  simpa [map_ofNat] using (isHomogeneous_X ℚ 2).C_mul (-720)

theorem jacobianNumeratorV_homogeneous :
    (2160 * (X 0 - X 1) : MvPolynomial (Fin 3) ℚ).IsHomogeneous (1 • 1) := by
  simpa [map_ofNat] using ((isHomogeneous_X ℚ 0).sub (isHomogeneous_X ℚ 1)).C_mul 2160

abbrev selmerJacobianCubicOpen := diagonalOpen ℚ 1 1 60 (X 0 + X 1)

def selmerJacobianU := diagonalFraction ℚ 1 1 60 1 (X 0 + X 1)
  linearSum_homogeneous 1 (-720 * X 2) jacobianNumeratorU_homogeneous

def selmerJacobianV := diagonalFraction ℚ 1 1 60 1 (X 0 + X 1)
  linearSum_homogeneous 1 (2160 * (X 0 - X 1)) jacobianNumeratorV_homogeneous

abbrev selmerWeierstrassOpen := Proj.basicOpen (selmerShortWeierstrass ℚ).projectiveGrading
  ((selmerShortWeierstrass ℚ).projectiveCoordinate 2)

def selmerWeierstrassCoordinate (i : Fin 3) : Γ(selmerJacobian.left, selmerWeierstrassOpen) :=
  (Proj.awayToSection (selmerShortWeierstrass ℚ).projectiveGrading
    ((selmerShortWeierstrass ℚ).projectiveCoordinate 2)).hom
      (Away.mk (selmerShortWeierstrass ℚ).projectiveGrading
        ((selmerShortWeierstrass ℚ).projectiveCoordinate_mem 2) 1
        ((selmerShortWeierstrass ℚ).projectiveCoordinate i)
        ((selmerShortWeierstrass ℚ).projectiveCoordinate_mem_one_smul i))

def tripleMorphism (E : Over (Spec (.of ℚ))) [GrpObj E] : E ⟶ E :=
  lift (lift (𝟙 E) (𝟙 E) ≫ μ[E]) (𝟙 E) ≫ μ[E]

theorem selmerShort_discriminant_ne_zero : (selmerShortWeierstrass ℚ).Δ ≠ 0 := by
  norm_num [selmerShortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem selmerShort_nonsingular (K : Type*) [Field K] [IsAlgClosed K] [Algebra ℚ K] :
    ∀ P : Fin 3 → K, P ≠ 0 →
      ((selmerShortWeierstrass ℚ).map (algebraMap ℚ K)).toProjective.Equation P →
      ((selmerShortWeierstrass ℚ).map (algebraMap ℚ K)).toProjective.Nonsingular P :=
  ((selmerShortWeierstrass ℚ).singular_points_of_weierstrass_cubic (K := K)).1.mpr
    selmerShort_discriminant_ne_zero

structure SelmerCubicGeometry where
  partials : pderiv 0 (diagonalCubicPolynomial ℚ 3 4 5) = 9 * X 0 ^ 2 ∧
    pderiv 1 (diagonalCubicPolynomial ℚ 3 4 5) = 12 * X 1 ^ 2 ∧
    pderiv 2 (diagonalCubicPolynomial ℚ 3 4 5) = 15 * X 2 ^ 2
  geometricSmoothness : ∀ x y z : AlgebraicClosure ℚ,
    9 * x ^ 2 = 0 → 12 * y ^ 2 = 0 → 15 * z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0
  geometricReductionSmoothness : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 3 → p ≠ 5 →
    ∀ x y z : AlgebraicClosure (ZMod p),
      9 * x ^ 2 = 0 → 12 * y ^ 2 = 0 → 15 * z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0
  [smooth : SmoothOfRelativeDimension 1 (selmerCubic ℚ).hom]
  projective : IsProjective (selmerCubic ℚ)
  [properCurve : IsProperCurve (selmerCubic ℚ).hom]
  [constantSections : HasConstantGlobalSections (selmerCubic ℚ).hom]
  [integral : IsIntegral (selmerCubic ℚ).left]
  degree : (diagonalCubicPolynomial ℚ 3 4 5).totalDegree = 3
  genusOne : genus (selmerCubic ℚ).hom = (3 - 1) * (3 - 2) / 2 ∧
    genus (selmerCubic ℚ).hom = 1
  goodReduction : ∀ p : ℕ, p.Prime → 7 ≤ p →
    SmoothOfRelativeDimension 1 (selmerCubic (ZMod p)).hom
  [jacobianIntegral : IsIntegral selmerJacobian.left]
  [jacobianSmooth : SmoothOfRelativeDimension 1 selmerJacobian.hom]
  [jacobianProper : IsProper selmerJacobian.hom]
  [jacobianConnected : GeometricallyConnected selmerJacobian.hom]
  [group : GrpObj selmerJacobian]
  [commutative : IsCommMonObj selmerJacobian]
  identity : η[selmerJacobian].left = (selmerShortWeierstrass ℚ).zeroSection
  cubicIsomorphism : selmerJacobianCubic ≅ selmerJacobian
  cubicIdentity : Set.range ((selmerShortWeierstrass ℚ).zeroSection ≫
      cubicIsomorphism.inv.left).base =
    {P | diagonalCubicClass ℚ 1 1 60 (X 2) ∈ P.asHomogeneousIdeal ∧
      diagonalCubicClass ℚ 1 1 60 (X 0 + X 1) ∈ P.asHomogeneousIdeal}
  cubicChartMap : selmerJacobianCubicOpen.toScheme ⟶ selmerWeierstrassOpen.toScheme
  cubicChartCompatibility : cubicChartMap ≫ selmerWeierstrassOpen.ι =
    selmerJacobianCubicOpen.ι ≫ cubicIsomorphism.hom.left
  cubicCoordinates :
    cubicChartMap.appTop.hom (selmerWeierstrassOpen.topIso.inv (selmerWeierstrassCoordinate 0)) =
      selmerJacobianCubicOpen.topIso.inv selmerJacobianU ∧
    cubicChartMap.appTop.hom (selmerWeierstrassOpen.topIso.inv (selmerWeierstrassCoordinate 1)) =
      selmerJacobianCubicOpen.topIso.inv selmerJacobianV
  scaling : (⟨Units.mk0 (2 : ℚ) two_ne_zero, 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℚ) •
    selmerShortWeierstrass ℚ = selmerMinimalWeierstrass ℚ
  scalingCoordinates : ∀ x y : ℚ, y ^ 2 = x ^ 3 - 24300 ↔
    (8 * y) ^ 2 = (4 * x) ^ 3 - 1555200
  globalMinimality : ∀ W : WeierstrassCurve ℤ,
    (∃ c : WeierstrassCurve.VariableChange ℚ,
      c • selmerMinimalWeierstrass ℚ = W.map (Int.castRingHom ℚ)) →
    (selmerMinimalWeierstrass ℤ).Δ ∣ W.Δ
  complexMultiplication : Nonempty
    (WeierstrassCurve.rationalEndSubring ℂ (selmerShortWeierstrass ℂ) ≃+*
      AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ))
  torsor : Torsor selmerJacobian (𝟙_ (Over (Spec (.of ℚ))))
  torsorCurve : torsor.total ≅ selmerCubic ℚ
  covering : torsor.total ⟶ selmerJacobian
  periodDividesThree : γ[selmerJacobian,torsor.total] ≫ covering =
    (tripleMorphism selmerJacobian ⊗ₘ covering) ≫ μ[selmerJacobian]
  coveringChartMap : selmerCoverOpen.toScheme ⟶ selmerWeierstrassOpen.toScheme
  coveringChartCompatibility : coveringChartMap ≫ selmerWeierstrassOpen.ι =
    selmerCoverOpen.ι ≫ torsorCurve.inv.left ≫ covering.left
  coveringCoordinates :
    coveringChartMap.appTop.hom (selmerWeierstrassOpen.topIso.inv (selmerWeierstrassCoordinate 0)) =
      selmerCoverOpen.topIso.inv selmerCoverU ∧
    coveringChartMap.appTop.hom (selmerWeierstrassOpen.topIso.inv (selmerWeierstrassCoordinate 1)) =
      selmerCoverOpen.topIso.inv selmerCoverV
  coveringEquation : selmerCoverV ^ 2 = selmerCoverU ^ 3 - 1555200
  [coverOpenNonempty : Nonempty selmerCoverOpen]
  [weierstrassOpenNonempty : Nonempty selmerWeierstrassOpen]
  functionFieldMap : selmerJacobian.left.functionField →+* (selmerCubic ℚ).left.functionField
  functionFieldCompatibility : ∀ s : Γ(selmerJacobian.left, selmerWeierstrassOpen),
    functionFieldMap (selmerJacobian.left.germToFunctionField selmerWeierstrassOpen s) =
      (selmerCubic ℚ).left.germToFunctionField selmerCoverOpen
        (selmerCoverOpen.topIso.hom
          (coveringChartMap.appTop.hom (selmerWeierstrassOpen.topIso.inv s)))
  [finiteDegree : letI := functionFieldMap.toAlgebra;
    Module.Finite selmerJacobian.left.functionField (selmerCubic ℚ).left.functionField]
  coveringDegree : letI := functionFieldMap.toAlgebra;
    Module.finrank selmerJacobian.left.functionField (selmerCubic ℚ).left.functionField = 9

/-- **Geometry and Jacobian of Selmer's cubic.** The projective plane cubic
$3x^3+4y^3+5z^3=0$ over $\mathbb Q$ is smooth, has degree three and cohomological genus one,
and has smooth reduction at every prime at least seven. Its Jacobian is the pointed cubic
$X^3+Y^3+60Z^3=0$, isomorphic to $v^2=u^3-1555200$ by
$u=-720Z/(X+Y)$ and $v=2160(X-Y)/(X+Y)$. Scaling $u=4x$, $v=8y$ gives the global minimal
model $y^2=x^3-24300$, with geometric endomorphism ring $\mathbb Z[\omega]$.
The original cubic is a torsor of period dividing three, with the degree-nine covering
$u=-4(AB+BC'+C'A)/(xyz)^2$, $v=-4(A-B)(B-C')(C'-A)/(xyz)^3$, where
$A=3x^3$, $B=4y^3$, $C'=5z^3$.

The Jacobian identification is expressed intrinsically by the elliptic-curve torsor.
Period dividing three is expressed by a covering equivariant for multiplication by three.
Global minimality means that the discriminant divides that of every integral isomorphic
Weierstrass equation. Complex multiplication is over $\mathbb C$; the ring used here is the
subring of additive point endomorphisms generated by zero and the rationally represented maps.
Covering degree is the degree of its function-field extension.

Sources: Ernst S. Selmer, *The Diophantine equation ax³+by³+cz³=0*, Acta Mathematica 85 (1951),
§§1, 9, <https://doi.org/10.1007/BF02395746>; J. W. S. Cassels, *Lectures on Elliptic Curves*
(1991), Chapter 18, <https://doi.org/10.1017/CBO9781139172530>; Barry Mazur,
*On the passage from local to global in number theory*, Bulletin AMS 29 (1993),
Theorem 1 and §9, <https://doi.org/10.1090/S0273-0979-1993-00414-2>. -/
public theorem_wanted selmer_cubic_geometry : Nonempty SelmerCubicGeometry

end MetaMathlibExt
