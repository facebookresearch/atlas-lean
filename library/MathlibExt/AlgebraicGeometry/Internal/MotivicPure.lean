/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicBase
public import MathlibExt.AlgebraicGeometry.Internal.MotivicLineTest

/-!
# Cancelling purely transcendental stabilisation

Use the line test over an infinite base field to detect scalars in purely transcendental
extensions. We apply it to algebraic elements, points on elliptic models and weighted solutions.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial IntermediateField Elliptic WeierstrassCurve

variable {k B K H : Type} [Field k] [Field B] [Field K] [Field H]

/-- A rational extension, with no choice of its transcendence basis fixed in the notation. -/
def PureOver (B K : Type) [Field B] [Field K] [Algebra B K] : Prop :=
  ∃ (σ : Type) (i : MvPolynomial σ B →ₐ[B] K),
    let _alg := i.toRingHom.toAlgebra; IsFractionRing (MvPolynomial σ B) K

variable [Algebra B K]

/-- For `PureOver B K` with infinite `B` and an embedding `j : K →+* H`, an element is in `B` if
every embedding into `RatFunc H` agreeing with `j` on `B` makes it constant. -/
theorem PureOver.test [Infinite B] (h : PureOver B K) (x : K) (j : K →+* H)
    (ht : ∀ f : K →+* RatFunc H, (∀ b : B, f (algebraMap B K b) =
      RatFunc.C (j (algebraMap B K b))) → ∃ c, f x = RatFunc.C c) :
    ∃ b, x = algebraMap B K b := by
  obtain ⟨σ, i, hi⟩ := h
  let alg := i.toRingHom.toAlgebra
  have hc (b : B) : algebraMap (MvPolynomial σ B) K (MvPolynomial.C b) =
      algebraMap B K b := i.commutes b
  obtain ⟨b, hb⟩ := line_test (k := B) (σ := σ) j x (fun f hf => ht f (by
    intro c
    simpa only [hc] using hf c))
  exact ⟨b, hb.trans (hc b)⟩

/-- An infinite base field is relatively algebraically closed in a purely transcendental
extension. -/
theorem PureOver.scalar [Infinite B] (h : PureOver B K) {x : K} (hx : IsAlgebraic B x) :
    ∃ b, x = algebraMap B K b := by
  apply h.test x (RingHom.id K)
  intro f hf
  by_contra hn
  apply RatFunc.transcendental_of_ne_C (f x) hn
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨p.map (algebraMap B K), mt (Polynomial.map_eq_zero_iff (algebraMap B K).injective).mp hp,
    ?_⟩
  have hcomp : (algebraMap K (RatFunc K)).comp (algebraMap B K) = f.comp (algebraMap B K) := by
    apply RingHom.ext
    intro b
    exact (hf b).symm
  rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def, he, map_zero]

private theorem rational_curve_map (a : H) :
    ∃ g : RatFunc H →+* CubicField a, ∀ c, g (RatFunc.C c) = algebraMap H _ c := by
  let x := Xf (model a)
  let g : RatFunc H →ₐ[H] CubicField a :=
    IsFractionRing.liftAlgHom (transcendental_iff_injective.mp (Xf_transcendental (model a)))
  exact ⟨g.toRingHom, g.commutes⟩

/-- For elliptic `model a` over infinite `B`, both coordinates of a point satisfying `OnModel` in a
purely transcendental extension lie in `B`. -/
theorem PureOver.model [Infinite B] (h : PureOver B K) {a : B} (hΔ : (model a).IsElliptic)
    {x y : K} (he : OnModel (algebraMap B K a) x y) :
    (∃ b, x = algebraMap B K b) ∧ ∃ b, y = algebraMap B K b := by
  have hx : ∃ b, x = algebraMap B K b := by
    let H := AlgebraicClosure K
    let j := algebraMap K H
    apply h.test x j
    intro f hf
    have hxy := he.map f
    rw [hf, ← RatFunc.algebraMap_eq_C] at hxy
    let A := j (algebraMap B K a)
    have hA : (Quintic.model A).IsElliptic := elliptic_map_model (j.comp (algebraMap B K)) hΔ
    have h₀ : (Quintic.model A).toAffine.Equation 0 0 := by
      rw [Affine.equation_iff']; simp [Quintic.model]
    exact elliptic_constant h₀ (on_model_iff.mpr hxy)
  obtain ⟨b, hb⟩ := hx
  refine ⟨⟨b, hb⟩, h.scalar ?_⟩
  let p : B[X] := X ^ 2 + C ((1 + a) * b + a ^ 2) * X - C (b ^ 3 + a * b ^ 2)
  have hp : p ≠ 0 := by
    intro h
    have hh := congrArg (fun f : B[X] => f.coeff 2) h
    simp only [p, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_zero]
      at hh
    norm_num at hh
  refine ⟨p, hp, ?_⟩
  rw [hb] at he
  unfold p
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
  rw [add_mul, ← add_assoc]
  exact he

variable [Algebra k B] [Algebra k K] [IsScalarTower k B K] {a : k} {r : Fin 4 → k}

/-- In a tower `k ⊆ B ⊆ K` with infinite `B` and `PureOver B K`, assume characteristic other than
five, `a ≠ 0`, elliptic `model a`, injective `r` and `m` coprime to five. The parameter `t` of
`Weighted a r m x y t u` lies in `B`. -/
theorem PureOver.parameter [Infinite B] (h : PureOver B K) (ha : a ≠ 0)
    (hΔ : (Quintic.model a).IsElliptic) (h₅ : (5 : k) ≠ 0) (hr : Function.Injective r)
    {x y t u : K} {m : ℕ} (hm : Nat.Coprime 5 m) (he : Weighted a r m x y t u) :
    ∃ b, t = algebraMap B K b := by
  let H := AlgebraicClosure K
  let j := algebraMap K H
  let i := j.comp (algebraMap k K)
  apply h.test t j
  intro f hf
  obtain ⟨g, hg⟩ := rational_curve_map (i a)
  have hc (c : k) : (g.comp f) (algebraMap k K c) = algebraMap H _ (i c) := by
    change g (f (algebraMap k K c)) = _
    rw [IsScalarTower.algebraMap_apply k B K c, hf, hg, ← IsScalarTower.algebraMap_apply k B K c]
    rfl
  obtain ⟨b, hb⟩ := he.constant_image ha hΔ h₅ hr hm i (g.comp f) hc
  exact ⟨b, g.injective (hb.trans (hg b).symm)⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
