/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from
`ZInQKernel/Contrib/OneProof/Ms7TS/Reduction.lean` and
`ZInQKernel/Contrib/OneProof/Ms7HK/TwoTorsionCore.lean`
(https://github.com/Deicyde/diophantine-z-q), compared with the source files at commit
`da12dc6bb96c11475f537fada92c3ed37f178376`.
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.NeronOggShafarevich

/-!
# Reduction of torsion points of order a unit of `O`, on a good model at a valuation subring `O`

Let `F → K` be fields, `O` a valuation subring of `K`, and `W` a Weierstrass curve over `F` whose
coefficients lie in `O` and whose discriminant is a unit of `O` (`WeierstrassCurve.IsGoodModel`).
Then `W` has an `O`-form `hW.model`. For a ring homomorphism `ρ : O →+* L` to a field `L` that
carries this `O`-form to a Weierstrass curve `Er` over `L` (for example the residue map of `O`
followed by an embedding of the residue field), this file defines the reduction map
`hW.reducePoint hρ : W(K) → Er(L)`: an affine point with `x ∈ O` (then also `y ∈ O`) reduces
coordinatewise, and every other point goes to `0`.

* `WeierstrassCurve.IsGoodModel.reducePoint_add`: for a natural number `n` that is a unit of `O`,
  the reduction map is additive on the `n`-torsion `W(K)[n]`.
* `WeierstrassCurve.IsGoodModel.reduceTorsion`: it restricts to a homomorphism
  `W(K)[n] →+ Er(L)[n]`, which is injective (`reduceTorsion_injective`).

The `n`-torsion points have integral coordinates by
`MetaMathlibExt.x_mem_valuationSubring_of_nsmul_eq_zero` (in
`AlgebraicGeometry/EllipticCurve/NeronOggShafarevich`); additivity compares the chord and tangent
constructions over `O` with those over `L`.

## References

* J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006,
  https://www.jmilne.org/math/Books/ectext6.pdf: Chapter II, Corollary 4.2, p. 63 (for a prime `p`
  and an integer `m` not divisible by `p`, multiplication by `m` is a bijection of the subgroup
  `E¹(ℚ_p)` of points reducing to the origin), and Corollary 5.7, p. 66 (for an elliptic curve `E`
  over `ℚ` with good reduction at `p`, that is `p ≠ 2` and `p ∤ Δ`, the reduction map
  `E(ℚ)_tors → Ē(𝔽_p)` is injective).
-/

public section

noncomputable section

open WeierstrassCurve.Affine

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- **A good model at a valuation subring.** For fields `F → K` and a valuation subring `O` of `K`,
a Weierstrass curve `W` over `F` is a good model at `O` if its coefficients `a₁, a₂, a₃, a₄, a₆`
lie in `O` (after `algebraMap F K`) and its discriminant has valuation `1`, that is, is a unit of
`O`. -/
structure IsGoodModel (O : ValuationSubring K) (W : WeierstrassCurve F) : Prop where
  /-- `a₁ ∈ O`. -/
  a₁_mem : algebraMap F K W.a₁ ∈ O
  /-- `a₂ ∈ O`. -/
  a₂_mem : algebraMap F K W.a₂ ∈ O
  /-- `a₃ ∈ O`. -/
  a₃_mem : algebraMap F K W.a₃ ∈ O
  /-- `a₄ ∈ O`. -/
  a₄_mem : algebraMap F K W.a₄ ∈ O
  /-- `a₆ ∈ O`. -/
  a₆_mem : algebraMap F K W.a₆ ∈ O
  /-- The discriminant is a unit of `O`. -/
  valuation_Δ : O.valuation (algebraMap F K W.Δ) = 1

namespace IsGoodModel

variable {O : ValuationSubring K} {W : WeierstrassCurve F}

/-- **The `O`-form of a good model.** For fields `F → K`, a valuation subring `O` of `K` and a
Weierstrass curve `W` over `F` that is a good model at `O`, the Weierstrass curve over `O` with
the coefficients of `W`. -/
@[expose] def model (hW : W.IsGoodModel O) : WeierstrassCurve O :=
  ⟨⟨_, hW.a₁_mem⟩, ⟨_, hW.a₂_mem⟩, ⟨_, hW.a₃_mem⟩, ⟨_, hW.a₄_mem⟩, ⟨_, hW.a₆_mem⟩⟩

/-- **The `O`-form of a good model maps back to the base change of the curve.** For fields
`F → K`, a valuation subring `O` of `K` and a good model `W` over `F` at `O`, the `O`-form, mapped
along the inclusion `O → K`, is `W⁄K`. -/
theorem model_map (hW : W.IsGoodModel O) : hW.model.toAffine.map O.subtype = W⁄K :=
  rfl

private theorem mem_baseChange (hW : W.IsGoodModel O) :
    (W⁄K).a₁ ∈ O ∧ (W⁄K).a₂ ∈ O ∧ (W⁄K).a₃ ∈ O ∧ (W⁄K).a₄ ∈ O ∧ (W⁄K).a₆ ∈ O :=
  ⟨hW.a₁_mem, hW.a₂_mem, hW.a₃_mem, hW.a₄_mem, hW.a₆_mem⟩

/-- **A good model is elliptic over `K`.** For fields `F → K`, a valuation subring `O` of `K` and a
good model `W` over `F` at `O`, the curve `W⁄K` is elliptic: its discriminant has valuation `1`,
so it is nonzero. -/
theorem isElliptic (hW : W.IsGoodModel O) : (W⁄K).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [show (W⁄K).Δ = algebraMap F K W.Δ from WeierstrassCurve.map_Δ _ _]
  intro h0
  have := hW.valuation_Δ
  rw [h0, map_zero] at this
  exact zero_ne_one this

private theorem isUnit_model_Δ (hW : W.IsGoodModel O) : IsUnit hW.model.Δ := by
  have h : ((hW.model.Δ : O) : K) = algebraMap F K W.Δ :=
    (WeierstrassCurve.map_Δ hW.model O.subtype).symm.trans (WeierstrassCurve.map_Δ W _)
  rw [O.valuation_eq_one_iff, h]
  exact hW.valuation_Δ

/-- **On a good model, an integral `x` has an integral `y`.** For fields `F → K`, a valuation
subring `O` of `K` and a good model `W` over `F` at `O`, a solution `(x, y)` of the Weierstrass
equation of `W⁄K` with `x ∈ O` has `y ∈ O`. -/
theorem y_mem (hW : W.IsGoodModel O) {x y : K} (h : (W⁄K).Equation x y) (hx : x ∈ O) :
    y ∈ O :=
  MetaMathlibExt.y_mem_valuationSubring_of_x_mem (W⁄K) O hW.a₁_mem hW.a₂_mem hW.a₃_mem hW.a₄_mem
    hW.a₆_mem h hx

private theorem slope_mem (hW : W.IsGoodModel O) {x₁ x₂ m : K} (hx₁ : x₁ ∈ O) (hx₂ : x₂ ∈ O)
    (h : (W⁄K).addX x₁ x₂ m ∈ O) : m ∈ O := by
  have hO : ∀ c : K, c ∈ O → O.valuation c ≤ 1 := fun c hc => (O.valuation_le_one_iff c).mpr hc
  by_contra hm
  have hmv : 1 < O.valuation m := not_le.mp (mt (O.valuation_le_one_iff m).mp hm)
  have hsq : O.valuation m < O.valuation m ^ 2 := by
    simpa using pow_lt_pow_right₀ hmv (show 1 < 2 by norm_num)
  have hrest : O.valuation ((W⁄K).a₁ * m - ((W⁄K).a₂ + x₁ + x₂)) < O.valuation (m ^ 2) := by
    rw [map_pow]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      calc O.valuation (W⁄K).a₁ * O.valuation m ≤ 1 * O.valuation m :=
            mul_le_mul_of_nonneg_right (hO _ hW.a₁_mem) zero_le
        _ = O.valuation m := one_mul _
        _ < O.valuation m ^ 2 := hsq
    · exact lt_of_le_of_lt (hO _ (O.add_mem _ _ (O.add_mem _ _ hW.a₂_mem hx₁) hx₂))
        (lt_trans hmv hsq)
  have hX : (W⁄K).addX x₁ x₂ m = m ^ 2 + ((W⁄K).a₁ * m - ((W⁄K).a₂ + x₁ + x₂)) := by
    rw [WeierstrassCurve.Affine.addX]; ring
  have hv : O.valuation ((W⁄K).addX x₁ x₂ m) = O.valuation m ^ 2 := by
    rw [hX, Valuation.map_add_eq_of_lt_left _ hrest, map_pow]
  exact absurd (hO _ h) (by rw [hv]; exact not_le.mpr (lt_trans hmv hsq))

end IsGoodModel

/-! ### Chord and tangent slopes -/

section Slopes

variable {L : Type*} [Field L] [DecidableEq L] (EL : WeierstrassCurve.Affine L)

omit [DecidableEq L] in
private theorem eq_negY_iff' (x y : L) : y = EL.negY x y ↔ 2 * y + EL.a₁ * x + EL.a₃ = 0 := by
  rw [WeierstrassCurve.Affine.negY]
  constructor <;> intro h <;> linear_combination h

private theorem slope_eq_of_chord {x₁ x₂ y₁ y₂ m : L} (hx : x₁ ≠ x₂)
    (h : m * (x₁ - x₂) = y₁ - y₂) : EL.slope x₁ x₂ y₁ y₂ = m := by
  rw [slope_of_X_ne hx, ← h, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx)]

private theorem slope_eq_of_tangent {x y m : L} (h : EL.Nonsingular x y)
    (hm : m * (2 * y + EL.a₁ * x + EL.a₃) = 3 * x ^ 2 + 2 * EL.a₂ * x + EL.a₄ - EL.a₁ * y) :
    y ≠ EL.negY x y ∧ EL.slope x x y y = m := by
  have hψ : 2 * y + EL.a₁ * x + EL.a₃ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    have hn := ((nonsingular_iff' _ _).mp h).2
    rcases hn with hn | hn
    · exact hn (by linear_combination hm)
    · exact hn h0
  have hy : y ≠ EL.negY x y := fun h' => hψ ((eq_negY_iff' EL x y).mp h')
  refine ⟨hy, ?_⟩
  have hden : y - EL.negY x y = 2 * y + EL.a₁ * x + EL.a₃ := by
    rw [WeierstrassCurve.Affine.negY]; ring
  rw [slope_of_Y_ne rfl hy, hden, ← hm, mul_div_cancel_right₀ _ hψ]

omit [DecidableEq L] in
private theorem secant_identity {x₁ x₂ y₁ y₂ m : L} (h₁ : EL.Equation x₁ y₁)
    (h₂ : EL.Equation x₂ y₂) (hx : x₁ ≠ x₂) (h : m * (x₁ - x₂) = y₁ - y₂) :
    m * (y₁ + y₂ + EL.a₁ * x₁ + EL.a₃) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + EL.a₂ * (x₁ + x₂) + EL.a₄ - EL.a₁ * y₂ := by
  have e₁ := (equation_iff' _ _).mp h₁
  have e₂ := (equation_iff' _ _).mp h₂
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  linear_combination (y₁ + y₂ + EL.a₁ * x₁ + EL.a₃) * h + e₁ - e₂

end Slopes

/-! ### The reduction map -/

namespace IsGoodModel

variable {O : ValuationSubring K} {W : WeierstrassCurve F}

/-- Integral points: `0`, or an affine point with `x ∈ O`. -/
private def IsIntegralPt (O : ValuationSubring K) {W : WeierstrassCurve F} :
    (W⁄K).Point → Prop
  | .zero => True
  | .some x _ _ => x ∈ O

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (hW : W.IsGoodModel O)
  {Er : WeierstrassCurve k} {ρ : O →+* L}

/-- **The curve a good model reduces to is elliptic.** For fields `F → K` and `k → L`, a valuation
subring `O` of `K`, a good model `W` over `F` at `O` (`hW : W.IsGoodModel O`), a Weierstrass curve
`Er` over `k`, and a ring homomorphism `ρ : O →+* L` carrying the `O`-form of `W` to `Er` over `L`
(`hρ : hW.model.toAffine.map ρ = Er⁄L`), the curve `Er⁄L` is elliptic: `ρ` maps the discriminant
of the `O`-form, a unit of `O`, to a unit. -/
theorem isElliptic_of_model_map_eq (hρ : hW.model.toAffine.map ρ = Er⁄L) : (Er⁄L).IsElliptic := by
  refine ⟨?_⟩
  rw [← hρ, WeierstrassCurve.map_Δ]
  exact hW.isUnit_model_Δ.map ρ

/-- **On a good model, reductions of integral points are points.** For fields `F → K` and
`k → L`, a valuation subring `O` of `K`, a good model `W` over `F` at `O` (`hW : W.IsGoodModel O`),
a Weierstrass curve `Er` over `k`, and a ring homomorphism `ρ : O →+* L` carrying the `O`-form of
`W` to `Er` over `L` (`hρ : hW.model.toAffine.map ρ = Er⁄L`): for a nonsingular point `(x, y)` of
`W⁄K` with `x, y ∈ O`, `(ρ x, ρ y)` is a nonsingular point of `Er⁄L`. -/
theorem nonsingular_reduce (hρ : hW.model.toAffine.map ρ = Er⁄L) {x y : K}
    (h : (W⁄K).Nonsingular x y) (hx : x ∈ O) (hy : y ∈ O) :
    (Er⁄L).Nonsingular (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩) := by
  have := hW.isElliptic_of_model_map_eq hρ
  refine equation_iff_nonsingular.mp ?_
  have hO : hW.model.toAffine.Equation ⟨x, hx⟩ ⟨y, hy⟩ :=
    ((map_equation (f := O.subtype) hW.model.toAffine Subtype.val_injective ⟨x, hx⟩
      ⟨y, hy⟩).mp (by exact h.1))
  have h' := hO.map ρ
  rwa [hρ] at h'

variable {hW}

open scoped Classical in
/-- **The reduction map on points of a good model.** Let `F → K` and `k → L` be fields, `O` a
valuation subring of `K`, `W` a good model over `F` at `O` (`hW : W.IsGoodModel O`), `Er` a
Weierstrass curve over `k`, and `ρ : O →+* L` a ring homomorphism carrying the `O`-form of `W` to
`Er` over `L` (`hρ : hW.model.toAffine.map ρ = Er⁄L`). The reduction map `W(K) → Er(L)` sends an
affine point `(x, y)` with `x ∈ O` (then also `y ∈ O`) to `(ρ x, ρ y)`, and every other point to
`0`. -/
@[expose] def reducePoint (hρ : hW.model.toAffine.map ρ = Er⁄L) : (W⁄K).Point → (Er⁄L).Point
  | .zero => 0
  | .some x y h =>
    if hx : x ∈ O then
      .some (ρ ⟨x, hx⟩) (ρ ⟨y, hW.y_mem h.1 hx⟩)
        (hW.nonsingular_reduce hρ h hx (hW.y_mem h.1 hx))
    else 0

variable (hρ : hW.model.toAffine.map ρ = Er⁄L)
include hρ

/-- **The reduction map of a good model sends `0` to `0`.** In the setting of
`IsGoodModel.reducePoint` (`hW : W.IsGoodModel O`, `hρ : hW.model.toAffine.map ρ = Er⁄L`),
`reducePoint hρ 0 = 0`. -/
theorem reducePoint_zero : reducePoint hρ 0 = 0 :=
  rfl

/-- **The reduction of an integral affine point of a good model.** In the setting of
`IsGoodModel.reducePoint` (`hW : W.IsGoodModel O`, `hρ : hW.model.toAffine.map ρ = Er⁄L`), an
affine point `(x, y)` of
`W⁄K` with `x ∈ O` reduces to `(ρ x, ρ y)`. -/
theorem reducePoint_some {x y : K} (h : (W⁄K).Nonsingular x y) (hx : x ∈ O) :
    reducePoint hρ (.some x y h) = .some (ρ ⟨x, hx⟩) (ρ ⟨y, hW.y_mem h.1 hx⟩)
      (hW.nonsingular_reduce hρ h hx (hW.y_mem h.1 hx)) := by
  simp only [reducePoint, hx, ↓reduceDIte]

/-- **The reduction of a nonintegral affine point of a good model is `0`.** In the setting of
`IsGoodModel.reducePoint` (`hW : W.IsGoodModel O`, `hρ : hW.model.toAffine.map ρ = Er⁄L`), an affine
point `(x, y)` of `W⁄K` with `x ∉ O` reduces to `0`. -/
theorem reducePoint_some_of_not_mem {x y : K} (h : (W⁄K).Nonsingular x y) (hx : x ∉ O) :
    reducePoint hρ (.some x y h) = 0 := by
  simp only [reducePoint, hx, ↓reduceDIte]

private theorem coeffs :
    (Er⁄L).a₁ = ρ hW.model.a₁ ∧ (Er⁄L).a₂ = ρ hW.model.a₂ ∧ (Er⁄L).a₃ = ρ hW.model.a₃ ∧
      (Er⁄L).a₄ = ρ hW.model.a₄ :=
  ⟨(congrArg WeierstrassCurve.a₁ hρ).symm, (congrArg WeierstrassCurve.a₂ hρ).symm,
    (congrArg WeierstrassCurve.a₃ hρ).symm, (congrArg WeierstrassCurve.a₄ hρ).symm⟩

private theorem map_addX (X₁ X₂ M : O) :
    ρ (hW.model.toAffine.addX X₁ X₂ M) = (Er⁄L).addX (ρ X₁) (ρ X₂) (ρ M) := by
  rw [← WeierstrassCurve.Affine.map_addX, hρ]

private theorem map_addY (X₁ X₂ Y₁ M : O) :
    ρ (hW.model.toAffine.addY X₁ X₂ Y₁ M) = (Er⁄L).addY (ρ X₁) (ρ X₂) (ρ Y₁) (ρ M) := by
  rw [← WeierstrassCurve.Affine.map_addY, hρ]

private theorem map_negY (X Y : O) :
    ρ (hW.model.toAffine.negY X Y) = (Er⁄L).negY (ρ X) (ρ Y) := by
  rw [← WeierstrassCurve.Affine.map_negY, hρ]

omit hρ in
private theorem coe_model_addX (X₁ X₂ M : O) :
    ((hW.model.toAffine.addX X₁ X₂ M : O) : K) = (W⁄K).addX X₁ X₂ M := by
  rw [← model_map hW]
  exact (WeierstrassCurve.Affine.map_addX O.subtype X₁ X₂ M).symm

omit hρ in
private theorem coe_model_addY (X₁ X₂ Y₁ M : O) :
    ((hW.model.toAffine.addY X₁ X₂ Y₁ M : O) : K) = (W⁄K).addY X₁ X₂ Y₁ M := by
  rw [← model_map hW]
  exact (WeierstrassCurve.Affine.map_addY O.subtype X₁ Y₁ X₂ M).symm

omit hρ in
private theorem coe_model_negY (X Y : O) :
    ((hW.model.toAffine.negY X Y : O) : K) = (W⁄K).negY X Y := by
  rw [← model_map hW]
  exact (WeierstrassCurve.Affine.map_negY O.subtype X Y).symm

private theorem tangent {X Y M : O}
    (h : M * (2 * Y + hW.model.a₁ * X + hW.model.a₃) =
      3 * X ^ 2 + 2 * hW.model.a₂ * X + hW.model.a₄ - hW.model.a₁ * Y) :
    ρ M * (2 * ρ Y + (Er⁄L).a₁ * ρ X + (Er⁄L).a₃) =
      3 * ρ X ^ 2 + 2 * (Er⁄L).a₂ * ρ X + (Er⁄L).a₄ - (Er⁄L).a₁ * ρ Y := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := coeffs hρ
  have h' := congrArg ρ h
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat] at h'
  rw [h₁, h₂, h₃, h₄]
  exact h'

private theorem reducePoint_add_some [DecidableEq K] [DecidableEq L] {x₁ y₁ x₂ y₂ : K}
    (h₁ : (W⁄K).Nonsingular x₁ y₁) (h₂ : (W⁄K).Nonsingular x₂ y₂) (hx₁ : x₁ ∈ O) (hx₂ : x₂ ∈ O)
    (hS : IsIntegralPt O (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂)) :
    reducePoint hρ (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) =
      reducePoint hρ (Point.some x₁ y₁ h₁) + reducePoint hρ (Point.some x₂ y₂ h₂) := by
  have hy₁ := hW.y_mem h₁.1 hx₁
  have hy₂ := hW.y_mem h₂.1 hx₂
  rw [reducePoint_some hρ h₁ hx₁, reducePoint_some hρ h₂ hx₂]
  by_cases hxy : x₁ = x₂ ∧ y₁ = (W⁄K).negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, reducePoint_zero]
    symm
    apply Point.add_of_Y_eq
    · exact congrArg ρ (Subtype.ext hxy.1)
    · rw [← map_negY hρ]
      exact congrArg ρ (Subtype.ext (hxy.2.trans (coe_model_negY ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩).symm))
  · have hS' : (W⁄K).addX x₁ x₂ ((W⁄K).slope x₁ x₂ y₁ y₂) ∈ O := by
      rw [Point.add_some hxy] at hS; exact hS
    have hm := hW.slope_mem hx₁ hx₂ hS'
    rw [Point.add_some hxy, reducePoint_some hρ _ hS']
    have hn₁ := hW.nonsingular_reduce hρ h₁ hx₁ hy₁
    have key : ¬(ρ ⟨x₁, hx₁⟩ = ρ ⟨x₂, hx₂⟩ ∧
        ρ ⟨y₁, hy₁⟩ = (Er⁄L).negY (ρ ⟨x₂, hx₂⟩) (ρ ⟨y₂, hy₂⟩)) ∧
        (Er⁄L).slope (ρ ⟨x₁, hx₁⟩) (ρ ⟨x₂, hx₂⟩) (ρ ⟨y₁, hy₁⟩) (ρ ⟨y₂, hy₂⟩) = ρ ⟨_, hm⟩ := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ = y₂ := by
          rcases Y_eq_of_X_eq h₁.1 h₂.1 hx with hy | hy
          · exact hy
          · exact absurd ⟨hx, hy⟩ hxy
        subst hx hy
        have hne : y₁ ≠ (W⁄K).negY x₁ y₁ := fun h' => hxy ⟨rfl, h'⟩
        have hψ : 2 * y₁ + (W⁄K).a₁ * x₁ + (W⁄K).a₃ ≠ 0 :=
          fun h0 => hne ((eq_negY_iff' _ x₁ y₁).mpr h0)
        have hK : (W⁄K).slope x₁ x₁ y₁ y₁ * (2 * y₁ + (W⁄K).a₁ * x₁ + (W⁄K).a₃) =
            3 * x₁ ^ 2 + 2 * (W⁄K).a₂ * x₁ + (W⁄K).a₄ - (W⁄K).a₁ * y₁ := by
          have hden : y₁ - (W⁄K).negY x₁ y₁ = 2 * y₁ + (W⁄K).a₁ * x₁ + (W⁄K).a₃ := by
            rw [WeierstrassCurve.Affine.negY]; ring
          rw [slope_of_Y_ne rfl hne, hden, div_mul_cancel₀ _ hψ]
        have hO : (⟨_, hm⟩ : O) * (2 * ⟨y₁, hy₁⟩ + hW.model.a₁ * ⟨x₁, hx₁⟩ + hW.model.a₃) =
            3 * ⟨x₁, hx₁⟩ ^ 2 + 2 * hW.model.a₂ * ⟨x₁, hx₁⟩ + hW.model.a₄ -
              hW.model.a₁ * ⟨y₁, hy₁⟩ := Subtype.ext (by push_cast; exact hK)
        obtain ⟨hne', hsl⟩ := slope_eq_of_tangent _ hn₁ (tangent hρ hO)
        exact ⟨fun h' => hne' h'.2, hsl⟩
      · have hch : (W⁄K).slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ := by
          rw [slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
        have hO : (⟨_, hm⟩ : O) * (⟨x₁, hx₁⟩ - ⟨x₂, hx₂⟩) = ⟨y₁, hy₁⟩ - ⟨y₂, hy₂⟩ :=
          Subtype.ext (by push_cast; exact hch)
        have hL := congrArg ρ hO
        simp only [map_mul, map_sub] at hL
        by_cases hxL : ρ ⟨x₁, hx₁⟩ = ρ ⟨x₂, hx₂⟩
        · have hyL : ρ ⟨y₁, hy₁⟩ = ρ ⟨y₂, hy₂⟩ := by
            rw [hxL, sub_self, mul_zero] at hL
            exact (sub_eq_zero.mp hL.symm)
          have hsec := secant_identity _ h₁.1 h₂.1 hx hch
          have hsO : (⟨_, hm⟩ : O) * (⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ + hW.model.a₁ * ⟨x₁, hx₁⟩ +
              hW.model.a₃) = ⟨x₁, hx₁⟩ ^ 2 + ⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩ + ⟨x₂, hx₂⟩ ^ 2 +
              hW.model.a₂ * (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) + hW.model.a₄ -
              hW.model.a₁ * ⟨y₂, hy₂⟩ := Subtype.ext (by push_cast; exact hsec)
          have hsL := congrArg ρ hsO
          simp only [map_add, map_mul, map_sub, map_pow] at hsL
          rw [← hxL, ← hyL] at hsL
          obtain ⟨c₁, c₂, c₃, c₄⟩ := coeffs hρ
          have htanL : ρ ⟨_, hm⟩ * (2 * ρ ⟨y₁, hy₁⟩ + (Er⁄L).a₁ * ρ ⟨x₁, hx₁⟩ + (Er⁄L).a₃) =
              3 * ρ ⟨x₁, hx₁⟩ ^ 2 + 2 * (Er⁄L).a₂ * ρ ⟨x₁, hx₁⟩ + (Er⁄L).a₄ -
                (Er⁄L).a₁ * ρ ⟨y₁, hy₁⟩ := by
            rw [c₁, c₂, c₃, c₄]
            linear_combination hsL
          obtain ⟨hne', hsl⟩ := slope_eq_of_tangent _ hn₁ htanL
          rw [← hxL, ← hyL]
          exact ⟨fun h' => hne' h'.2, hsl⟩
        · exact ⟨fun h' => hxL h'.1, slope_eq_of_chord _ hxL hL⟩
    obtain ⟨hxy', hsl⟩ := key
    rw [Point.add_some hxy', Point.some.injEq, hsl, ← map_addX hρ, ← map_addY hρ]
    exact ⟨congrArg ρ (Subtype.ext (coe_model_addX (hW := hW) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨_, hm⟩).symm),
      congrArg ρ (Subtype.ext
        (coe_model_addY (hW := hW) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨y₁, hy₁⟩ ⟨_, hm⟩).symm)⟩

private theorem reducePoint_add_of_isIntegralPt [DecidableEq K] [DecidableEq L]
    {P Q : (W⁄K).Point} (hP : IsIntegralPt O P) (hQ : IsIntegralPt O Q)
    (hPQ : IsIntegralPt O (P + Q)) :
    reducePoint hρ (P + Q) = reducePoint hρ P + reducePoint hρ Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change reducePoint hρ (0 + 0) = reducePoint hρ 0 + reducePoint hρ 0
    rw [add_zero, reducePoint_zero, add_zero]
  · change reducePoint hρ (0 + _) = reducePoint hρ 0 + _
    rw [zero_add, reducePoint_zero, zero_add]
  · change reducePoint hρ (_ + 0) = _ + reducePoint hρ 0
    rw [add_zero, reducePoint_zero, add_zero]
  · exact reducePoint_add_some hρ h₁ h₂ hP hQ hPQ

omit hρ in
private theorem isIntegralPt_of_mem_torsionBy [DecidableEq K] (hW : W.IsGoodModel O) {n : ℕ}
    (hn : (n : K) ∉ O.nonunits) {P : (W⁄K).Point}
    (hP : P ∈ Submodule.torsionBy ℤ (W⁄K).Point n) : IsIntegralPt O P := by
  have := hW.isElliptic
  rcases P with _ | ⟨x, y, h⟩
  · trivial
  · rw [Submodule.mem_torsionBy_iff, natCast_zsmul] at hP
    exact MetaMathlibExt.x_mem_valuationSubring_of_nsmul_eq_zero (W⁄K) O hW.a₁_mem hW.a₂_mem
      hW.a₃_mem hW.a₄_mem hW.a₆_mem hn h hP

/-- **Reduction is additive on torsion of order a unit of `O`.** In the setting of
`IsGoodModel.reducePoint` (fields `F → K` and `k → L`, a valuation subring `O` of `K`,
`hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`), let `n` be
a natural number that is a unit of `O` (`(n : K) ∉ O.nonunits`). For points `P` and `Q` of `W⁄K`
with `n • P = 0` and `n • Q = 0`,
`reducePoint hρ (P + Q) = reducePoint hρ P + reducePoint hρ Q`. -/
theorem reducePoint_add [DecidableEq K] [DecidableEq L] {n : ℕ} (hn : (n : K) ∉ O.nonunits)
    {P Q : (W⁄K).Point} (hP : P ∈ Submodule.torsionBy ℤ (W⁄K).Point n)
    (hQ : Q ∈ Submodule.torsionBy ℤ (W⁄K).Point n) :
    reducePoint hρ (P + Q) = reducePoint hρ P + reducePoint hρ Q :=
  reducePoint_add_of_isIntegralPt hρ (isIntegralPt_of_mem_torsionBy hW hn hP)
    (isIntegralPt_of_mem_torsionBy hW hn hQ)
    (isIntegralPt_of_mem_torsionBy hW hn (add_mem hP hQ))

private theorem reducePoint_mem_torsionBy [DecidableEq K] [DecidableEq L] {n : ℕ}
    (hn : (n : K) ∉ O.nonunits) {P : (W⁄K).Point}
    (hP : P ∈ Submodule.torsionBy ℤ (W⁄K).Point n) :
    reducePoint hρ P ∈ Submodule.torsionBy ℤ (Er⁄L).Point n := by
  have hsmul : ∀ m : ℕ, reducePoint hρ (m • P) = m • reducePoint hρ P := by
    intro m
    induction m with
    | zero => rw [zero_smul, zero_smul, reducePoint_zero]
    | succ m ih =>
      rw [succ_nsmul, succ_nsmul, reducePoint_add hρ hn (Submodule.smul_of_tower_mem _ m hP) hP,
        ih]
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul] at hP ⊢
  rw [← hsmul, hP, reducePoint_zero]

/-- **Reduction on torsion of order a unit of `O`.** In the setting of `IsGoodModel.reducePoint`
(fields `F → K` and `k → L`, a valuation subring `O` of `K`, `hW : W.IsGoodModel O`, and
`hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`), let `n` be a natural number that is a
unit of `O` (`(n : K) ∉ O.nonunits`). The reduction map restricts to a group homomorphism
`W(K)[n] →+ Er(L)[n]`. -/
def reduceTorsion [DecidableEq K] [DecidableEq L] {n : ℕ} (hn : (n : K) ∉ O.nonunits) :
    Submodule.torsionBy ℤ (W⁄K).Point n →+ Submodule.torsionBy ℤ (Er⁄L).Point n where
  toFun P := ⟨reducePoint hρ P, reducePoint_mem_torsionBy hρ hn P.2⟩
  map_zero' := Subtype.ext (reducePoint_zero hρ)
  map_add' P Q := Subtype.ext (reducePoint_add hρ hn P.2 Q.2)

/-- **`reduceTorsion` on underlying points, for torsion of order a unit of `O`.** In the setting
of `IsGoodModel.reduceTorsion`, the image of `P` is `reducePoint hρ P`. -/
theorem coe_reduceTorsion [DecidableEq K] [DecidableEq L] {n : ℕ} (hn : (n : K) ∉ O.nonunits)
    (P : Submodule.torsionBy ℤ (W⁄K).Point n) :
    (reduceTorsion hρ hn P : (Er⁄L).Point) = reducePoint hρ P :=
  (rfl)

/-- **Reduction is injective on torsion of order a unit of `O`.** In the setting of
`IsGoodModel.reducePoint` (fields `F → K` and `k → L`, a valuation subring `O` of `K`,
`hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`), let `n` be
a natural number that is a unit of `O` (`(n : K) ∉ O.nonunits`). Then `reduceTorsion hρ hn`,
`W(K)[n] →+ Er(L)[n]`, is injective: an `n`-torsion point is `0` or affine with `x ∈ O`, and an
affine point with `x ∈ O` reduces to an affine point.

Source: J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter II, Corollary 5.7,
p. 66, which states that the reduction map `E(ℚ)_tors → Ē(𝔽_p)` is injective for an elliptic curve
`E` over `ℚ` with good reduction at `p` (`p ≠ 2` and `p ∤ Δ`). For `K = ℚ`, `O = ℤ_(p)` and `ρ` the
reduction modulo `p`, this theorem is that corollary restricted to the `n`-torsion with `p ∤ n`. -/
theorem reduceTorsion_injective [DecidableEq K] [DecidableEq L] {n : ℕ}
    (hn : (n : K) ∉ O.nonunits) : Function.Injective (reduceTorsion hρ hn) := by
  refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
  have h0 : reducePoint hρ (P : (W⁄K).Point) = 0 := congrArg Subtype.val hP
  apply Subtype.ext
  have hint := isIntegralPt_of_mem_torsionBy hW hn P.2
  rcases hP' : (P : (W⁄K).Point) with _ | ⟨x, y, h⟩
  · rfl
  · rw [hP'] at h0 hint
    rw [reducePoint_some hρ h hint] at h0
    cases h0

end IsGoodModel

end WeierstrassCurve
