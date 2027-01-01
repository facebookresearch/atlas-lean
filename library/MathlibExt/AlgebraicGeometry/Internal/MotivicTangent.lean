/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicPole
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# A tangent derivation on the elliptic function field

Lift the generic point to the dual numbers by using the two partial derivatives in reverse
order with one sign changed. Projection onto the infinitesimal component then yields the
required derivation.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

open WeierstrassCurve Polynomial TrivSqZeroExt

variable {k A K : Type} [Field k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]

private abbrev Dual (K : Type) := TrivSqZeroExt K K

/-- A lift to dual numbers of the inclusion into a fraction field induces a derivation. -/
theorem derive_of_dual [Algebra A K] [IsFractionRing A K] [IsScalarTower k A K]
    (f : A →ₐ[k] TrivSqZeroExt K K) (hf : ∀ a, (f a).fst = algebraMap A K a) :
    ∃ D : Derivation k K K, ∀ a, D (algebraMap A K a) = (f a).snd := by
  have hu (y : nonZeroDivisors A) : IsUnit (f y) := by
    rw [isUnit_iff_isUnit_fst, hf]
    exact IsLocalization.map_units K y
  let F : K →ₐ[k] Dual K := IsLocalization.liftAlgHom hu
  have hF (a : A) : F (algebraMap A K a) = f a := by
    rw [show F = _ from rfl, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    rfl
  have hfst (x : K) : (F x).fst = x := by
    let g := (fstHom k K K).comp F
    have hg : g.toRingHom = RingHom.id K := by
      apply IsFractionRing.ringHom_ext (A := A)
      intro a
      change (F (algebraMap A K a)).fst = algebraMap A K a
      rw [hF, hf]
    exact DFunLike.congr_fun hg x
  let d : K →ₗ[k] K := {
    toFun := fun x => (F x).snd
    map_add' := fun x y => by rw [map_add, snd_add]
    map_smul' := fun c x => by rw [map_smul, snd_smul]; rfl }
  have hd (x y : K) : d (x * y) = x • d y + y • d x := by
    change (F (x * y)).snd = x • (F y).snd + y • (F x).snd
    rw [map_mul, snd_mul, hfst, hfst, IsCentralScalar.op_smul_eq_smul]
  refine ⟨Derivation.mk' d hd, fun a => ?_⟩
  change (F (algebraMap A K a)).snd = _
  rw [hF]

private theorem tangent (a b c d e x y : K)
    (he : y ^ 2 + a * x * y + c * y - (x ^ 3 + b * x ^ 2 + d * x + e) = 0) :
    let r : Dual K := (x, 2*y + a*x + c)
    let s : Dual K := (y, 3*x^2 + 2*b*x + d - a*y)
    s ^ 2 + (inl a * r + inl c) * s - (r ^ 3 + inl b * r ^ 2 + inl d * r + inl e) = 0 := by
  intro r s
  have hx : r.fst = x := rfl
  have hy : s.fst = y := rfl
  have hdx : r.snd = 2*y + a*x + c := rfl
  have hdy : s.snd = 3*x^2 + 2*b*x + d - a*y := rfl
  apply TrivSqZeroExt.ext
  · simp only [hx, hy, fst_sub, fst_add, fst_pow, fst_mul, fst_inl, fst_zero]
    rw [add_mul, ← add_assoc]
    exact he
  · simp only [hx, hy, hdx, hdy, snd_sub, snd_add, snd_mul, snd_pow, fst_mul, fst_add, fst_inl,
      snd_inl, snd_zero, fst_pow, IsCentralScalar.op_smul_eq_smul, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring

/-- A derivation with the prescribed coordinate values. -/
theorem exists_tangent (W : WeierstrassCurve k) :
    let K := W.toAffine.FunctionField
    let i := algebraMap k K
    let x := Xf W
    let y := Yf W
    ∃ D : Derivation k K K, D x = 2*y + i W.a₁*x + i W.a₃ ∧
      D y = 3*x^2 + 2*i W.a₂*x + i W.a₄ - i W.a₁*y := by
  intro K i x y
  let A := W.toAffine.CoordinateRing
  let r : Dual K := (x, 2*y + i W.a₁*x + i W.a₃)
  let s : Dual K := (y, 3*x^2 + 2*i W.a₂*x + i W.a₄ - i W.a₁*y)
  let j : k[X] →ₐ[k] Dual K := aeval r
  have h := image_equation W AlgEquiv.refl
  rw [Affine.equation_iff'] at h
  have he : W.toAffine.polynomial.eval₂ j.toRingHom s = 0 := by
    change (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)).eval₂ j.toRingHom s = 0
    simp only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C,
      j, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.map_pow, _root_.map_add,
      _root_.map_mul, aeval_C, aeval_X]
    exact tangent (i W.a₁) (i W.a₂) (i W.a₃) (i W.a₄) (i W.a₆) x y h
  let f : A →ₐ[k] Dual K := AdjoinRoot.liftAlgHom W.toAffine.polynomial j s he
  have hx : f W.affineX = r := (AdjoinRoot.liftAlgHom_of _ j _ he X).trans (aeval_X _)
  have hy : f W.affineY = s := AdjoinRoot.liftAlgHom_root _ j _ he
  have hf : ∀ a, (f a).fst = algebraMap A K a := by
    have heq : (fstHom k K K).comp f = IsScalarTower.toAlgHom k A K := by
      apply AdjoinRoot.algHom_ext'
      · apply Polynomial.algHom_ext
        change (f W.affineX).fst = x
        rw [hx]; rfl
      · change (f W.affineY).fst = y
        rw [hy]; rfl
    exact fun a => DFunLike.congr_fun heq a
  obtain ⟨D, hD⟩ := derive_of_dual f hf
  refine ⟨D, (hD W.affineX).trans ?_, (hD W.affineY).trans ?_⟩
  · rw [hx]; rfl
  · rw [hy]; rfl

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic
