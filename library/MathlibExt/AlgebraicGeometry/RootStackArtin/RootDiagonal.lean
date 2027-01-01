/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.DiagonalCoordinates
public import MathlibExt.AlgebraicGeometry.RootStackArtin.RelativeAffinePoints
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramedRoot

/-!
# The diagonal over framed roots

The two coordinate equations give a relative affine scheme representing the isomorphism
presheaf for two framed roots, naturally on every test scheme.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace RootDiagonal
open CategoryTheory _root_.AlgebraicGeometry Opposite LaurentPolynomial
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.RootStacks FramedCoordinates DiagonalCoordinates
open RelativeAffinePoints
open Pseudofunctor.LocallyDiscreteOpToCat
universe u
variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} (R : RootStack L s n)
variable {T : Over X} (x y : R.pseudofunctor.obj (.mk (op T)))
variable (e : structureModule T.left ≅ ((R.fibre T).functor.obj x).module)
variable (f : structureModule T.left ≅ ((R.fibre T).functor.obj y).module)

/-- The native Hom presheaf viewed on the ordinary slice of the test scheme. -/
abbrev diag := T.iteratedSliceBackward.op ⋙ R.pseudofunctor.presheafHom x y

/-- The section coordinate of the first root in its chosen frame. -/
abbrev sx := sectionCoord ((R.fibre T).functor.obj x) e
/-- The ratio of the two induced power frames. -/
abbrev coeff := (ratio (powerBasis ((R.fibre T).functor.obj x) e)
  (powerBasis ((R.fibre T).functor.obj y) f)).val

/-- The ideal of the section and power compatibility equations. -/
abbrev I := FramedRoot.isomIdeal (sx R x e) (sx R y f)
    (coeff R x y e f) 1 n
/-- The algebra of functions on the isomorphism locus in the multiplicative group. -/
abbrev ring := LaurentPolynomial Γ(T.left, ⊤) ⧸ I R x y e f

/-- The affine scheme of units preserving both section and power coordinates. -/
def model := schemeOver T.left (ring R x y e f)

/-- The scheme side of the diagonal comparison in coordinates. -/
def ringCoords (W : Over T.left) : (W ⟶ model R x y e f) ≃
    {z : Γ(W.left, ⊤)ˣ // z.val * W.hom.appTop (sx R x e) = W.hom.appTop (sx R y f) ∧
      z.val ^ n = W.hom.appTop (coeff R x y e f)} := by
  letI alg := algebraOn T.left W
  let c := FramedRoot.isomPointsEquiv (B := Γ(W.left, ⊤)) (sx R x e) (sx R y f)
    (coeff R x y e f) 1 n
  refine (points T.left (ring R x y e f) W).trans (c.trans (Equiv.subtypeEquivRight fun z ↦ ?_))
  rw [map_one, mul_one]; rfl

/-- The representing equivalence on each scheme over the parameter. -/
def comparison (W : Over T.left) : (W ⟶ model R x y e f) ≃ (diag R x y).obj (op W) :=
  (ringCoords R x y e f W).trans (nativeCoords R (T.iteratedSliceBackward.obj W).hom x y e f).symm

/-- Pull back the comparison unit along a test map over the specified base. -/
lemma nativeCoords_pull' {W V : Over X} (p : W ⟶ T) (k : V ⟶ W) (q : V ⟶ T) (hk : k ≫ p = q)
    (h : (R.pseudofunctor.map p.op.toLoc).toFunctor.obj x ⟶
      (R.pseudofunctor.map p.op.toLoc).toFunctor.obj y) :
    (nativeCoords R q x y e f (pullHom h k q q hk hk)).val =
      Units.map k.left.appTop.hom.toMonoidHom (nativeCoords R p x y e f h).val := by
  subst q
  exact nativeCoords_pull R p x y e f k h

/-- After framing the two root lines, their native isomorphism presheaf is represented by
the two-equation closed subscheme of the multiplicative group over the test scheme. -/
def framedRepresentation : (diag R x y).RepresentableBy (model R x y e f) where
  homEquiv := comparison R x y e f _
  homEquiv_comp {V W} k g := by
    let p := (T.iteratedSliceBackward.obj W).hom
    let q := (T.iteratedSliceBackward.obj V).hom
    let a := (T.iteratedSliceBackward.map k).left
    apply (nativeCoords R q x y e f).injective
    apply Subtype.ext
    have ha : a ≫ p = q := Over.w (T.iteratedSliceBackward.map k)
    change _ = (nativeCoords R q x y e f (pullHom (comparison R x y e f W g) a q q ha ha)).val
    rw [nativeCoords_pull' R x y e f p a q ha]
    change ((nativeCoords R q x y e f) ((nativeCoords R q x y e f).symm _)).val =
      Units.map _ ((nativeCoords R p x y e f) ((nativeCoords R p x y e f).symm _)).val
    erw [(nativeCoords R q x y e f).apply_symm_apply (ringCoords R x y e f V (k ≫ g)),
      (nativeCoords R p x y e f).apply_symm_apply (ringCoords R x y e f W g)]
    apply Units.ext
    exact points_map T.left (ring R x y e f) k g (Ideal.Quotient.mk _ (LaurentPolynomial.T 1))

end RootDiagonal
end AlgebraicGeometry.RootStackArtin
