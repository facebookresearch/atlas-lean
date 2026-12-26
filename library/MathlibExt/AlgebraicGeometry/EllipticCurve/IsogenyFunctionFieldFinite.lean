/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyComp
public import MathlibExt.AlgebraicGeometry.EllipticCurve.LocalRingAtInfinity

/-!
# The function field extension of an isogeny

For a nonzero isogeny `φ : W₁ → W₂`, the function field `F(W₁)` is finite-dimensional over the
image of the pullback `φ^*` (`WeierstrassCurve.Isogeny.finiteDimensional_fieldRange_pullback`).
Along the way, the function field of an elliptic curve has transcendence degree at most `1`.

## References

* J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2020, Chapter II, Proposition 1.5.
-/

@[expose] public section

universe u

namespace WeierstrassCurve

variable {F : Type u} [Field F]

namespace Isogeny

open Polynomial IntermediateField

/-- A function with a pole at the origin is transcendental over the constants. -/
private theorem transcendental_of_one_lt (W : WeierstrassCurve F)
    {f : (Affine.baseChange W F).FunctionField} (h : 1 < W.valuationAtInfinity f) :
    Transcendental F f := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact absurd h (not_lt.mpr (le_of_eq ((Valuation.map_zero _).trans (by rfl)) |>.trans
      zero_le_one))
  exact Valuation.transcendental_of_ne_one (v := W.valuationAtInfinity) F f hf0 (ne_of_gt h)

/-- The generic `y` is integral over `F(x)`, by the Weierstrass equation. -/
private theorem isIntegral_genericY (W : WeierstrassCurve F) :
    _root_.IsIntegral F⟮Affine.genericX W F⟯ (Affine.genericY W F) := by
  set x := Affine.genericX W F
  set y := Affine.genericY W F
  have hx : ∀ c : F, (algebraMap F (Affine.baseChange W F).FunctionField c) ∈ F⟮x⟯ :=
    fun c => IntermediateField.algebraMap_mem _ c
  have hxm : x ∈ F⟮x⟯ := IntermediateField.mem_adjoin_simple_self F x
  let b : F⟮x⟯ := ⟨algebraMap F _ W.a₁ * x + algebraMap F _ W.a₃,
    add_mem (mul_mem (hx _) hxm) (hx _)⟩
  let c : F⟮x⟯ := ⟨-(x ^ 3 + algebraMap F _ W.a₂ * x ^ 2 + algebraMap F _ W.a₄ * x +
    algebraMap F _ W.a₆), neg_mem (add_mem (add_mem (add_mem (pow_mem hxm 3)
      (mul_mem (hx _) (pow_mem hxm 2))) (mul_mem (hx _) hxm)) (hx _))⟩
  refine ⟨X ^ 2 + C b * X + C c, by monicity!, ?_⟩
  have heq := Affine.generic_equation W F
  rw [Affine.equation_iff] at heq
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, b, c]
  change y ^ 2 + (algebraMap F _ W.a₁ * x + algebraMap F _ W.a₃) * y +
    -(x ^ 3 + algebraMap F _ W.a₂ * x ^ 2 + algebraMap F _ W.a₄ * x + algebraMap F _ W.a₆) = 0
  simp only [Affine.baseChange_a₁, Affine.baseChange_a₂, Affine.baseChange_a₃,
    Affine.baseChange_a₄, Affine.baseChange_a₆] at heq
  linear_combination heq

/-- The function field of `W` is finite-dimensional over any intermediate field `K` over which
the generic `x` and the generic `y` are both integral, since `x` and `y` generate it. -/
private theorem finiteDimensional_of_isIntegral_genericX_genericY (W : WeierstrassCurve F)
    (K : IntermediateField F (Affine.baseChange W F).FunctionField)
    (hx : _root_.IsIntegral K (Affine.genericX W F))
    (hy : _root_.IsIntegral K (Affine.genericY W F)) :
    FiniteDimensional K (Affine.baseChange W F).FunctionField := by
  have htop : K⟮Affine.genericX W F, Affine.genericY W F⟯ = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top F
      (Affine.FunctionField.adjoin_X_Y_eq_top (Affine.baseChange W F))
  have hfin : FiniteDimensional K K⟮Affine.genericX W F, Affine.genericY W F⟯ :=
    IntermediateField.finiteDimensional_adjoin_pair hx hy
  let e : K⟮Affine.genericX W F, Affine.genericY W F⟯ ≃ₐ[K]
      (Affine.baseChange W F).FunctionField :=
    (IntermediateField.equivOfEq htop).trans (IntermediateField.topEquiv (F := K))
  exact e.toLinearEquiv.finiteDimensional

-- The function field of a Weierstrass curve is algebraic over `F(x)`; public for reuse by the
-- invariant differential in the function field.
theorem isAlgebraic_adjoin_genericX (W : WeierstrassCurve F) :
    Algebra.IsAlgebraic F⟮Affine.genericX W F⟯ (Affine.baseChange W F).FunctionField := by
  have := finiteDimensional_of_isIntegral_genericX_genericY W F⟮Affine.genericX W F⟯
    (isIntegral_algebraMap (x := AdjoinSimple.gen F (Affine.genericX W F))) (isIntegral_genericY W)
  exact Algebra.IsAlgebraic.of_finite _ _

/-- The function field of a Weierstrass curve has transcendence degree at most `1`. -/
private theorem trdeg_le_one (W : WeierstrassCurve F) :
    Algebra.trdeg F (Affine.baseChange W F).FunctionField ≤
      Cardinal.mk PUnit.{u + 1} := by
  set x := Affine.genericX W F
  have := isAlgebraic_adjoin_genericX W
  have : Algebra.IsAlgebraic (Algebra.adjoin F {x}) (Affine.baseChange W F).FunctionField :=
    ⟨fun z => IntermediateField.isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic z)⟩
  simpa only [Cardinal.mk_singleton, Cardinal.mk_punit] using
    Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({x} : Set _)

-- A function with a pole at the origin generates a subfield over which the function field is
-- algebraic.
theorem isAlgebraic_adjoin_of_one_lt (W : WeierstrassCurve F)
    {t : (Affine.baseChange W F).FunctionField} (ht : 1 < W.valuationAtInfinity t) :
    Algebra.IsAlgebraic F⟮t⟯ (Affine.baseChange W F).FunctionField := by
  have hi : AlgebraicIndependent F (fun _ : PUnit.{u + 1} => t) :=
    algebraicIndependent_unique_type_iff.mpr (transcendental_of_one_lt W ht)
  have hb : IsTranscendenceBasis F (fun _ : PUnit.{u + 1} => t) :=
    hi.isTranscendenceBasis_of_trdeg_le_of_finite (trdeg_le_one W)
  have := hb.isAlgebraic_field
  rwa [Set.range_const] at this

variable {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- **The function field extension of an isogeny is finite.** For a nonzero isogeny
`φ : W₁ → W₂` of elliptic curves over a field `F`, the function field `F(W₁)` is finite-dimensional
over the image of the pullback `φ^* : F(W₂) → F(W₁)`. The function `x ∘ φ` has a pole at the origin,
so it is transcendental over `F`; as `F(W₁)` has transcendence degree `1` (it is algebraic over
`F(x)`), `F(W₁)` is algebraic over `F(x ∘ φ)`, and it is generated by `x` and `y`.

Source: J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2020, Chapter II, proof of
Proposition 1.5, p. 49, whose proof uses the norm from `k(E)` to `φ^* k(E′)`; the finiteness is
worked out here. -/
theorem finiteDimensional_fieldRange_pullback {φ : Isogeny W₁ W₂} (hφ : φ ≠ 0) :
    FiniteDimensional (φ.pullback hφ).fieldRange (Affine.baseChange W₁ F).FunctionField := by
  set M := (φ.pullback hφ).fieldRange
  set t := φ.point.xc
  have htM : F⟮t⟯ ≤ M := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨Affine.genericX W₂ F, pullback_genericX φ hφ⟩
  have halg := isAlgebraic_adjoin_of_one_lt W₁ (one_lt_valuationAtInfinity_xc hφ)
  let _ : Algebra F⟮t⟯ M := (IntermediateField.inclusion htM).toAlgebra
  have : IsScalarTower F⟮t⟯ M (Affine.baseChange W₁ F).FunctionField :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : ∀ z : (Affine.baseChange W₁ F).FunctionField, _root_.IsIntegral M z :=
    fun z => ((Algebra.IsAlgebraic.isAlgebraic (R := F⟮t⟯) z).isIntegral).tower_top
  exact finiteDimensional_of_isIntegral_genericX_genericY W₁ M
    (hint (Affine.genericX W₁ F)) (hint (Affine.genericY W₁ F))

end Isogeny

end WeierstrassCurve
