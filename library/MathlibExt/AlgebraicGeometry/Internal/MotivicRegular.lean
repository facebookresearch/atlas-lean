/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicDerivativeOrder

/-!
# Regularity of the tangent derivation

The tangent derivation is regular at infinity and, when the affine coordinate ring is Dedekind, at
every finite place. For a smooth curve over algebraically closed constants we use these places to
test constancy.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

open WeierstrassCurve WithZero IsDedekindDomain Polynomial

variable {k : Type} [Field k] (W : WeierstrassCurve k)

/-- The two coordinate identities defining the tangent derivation. -/
def Tangent (D : Derivation k W.toAffine.FunctionField W.toAffine.FunctionField) : Prop :=
  let i := algebraMap k W.toAffine.FunctionField
  D (Xf W) = 2 * Yf W + i W.a₁ * Xf W + i W.a₃ ∧
    D (Yf W) = 3 * Xf W ^ 2 + 2 * i W.a₂ * Xf W + i W.a₄ - i W.a₁ * Yf W

variable {D : Derivation k W.toAffine.FunctionField W.toAffine.FunctionField}

/-- When the affine coordinate ring is Dedekind, the tangent derivation preserves the valuation
ring of each height-one prime. -/
theorem regular_finite [IsDedekindDomain W.toAffine.CoordinateRing]
    (h : Tangent W D) (P : HeightOneSpectrum W.toAffine.CoordinateRing) :
    RegularDerivative (P.valuation W.toAffine.FunctionField) D := by
  let K := W.toAffine.FunctionField
  let A := W.toAffine.CoordinateRing
  let v := P.valuation K
  let R := regularRing v D
  let i := algebraMap k K
  let j := algebraMap A K
  have hc := finite_trivial W P
  have hcon (c : k) : i c ∈ R := constant_regular hc D c
  have hX : Xf W ∈ R := by
    refine ⟨P.valuation_le_one _, ?_⟩
    rw [h.1]
    have he : 2 * Yf W + i W.a₁ * Xf W + i W.a₃ =
        j (2 * W.affineY + algebraMap k A W.a₁ * W.affineX + algebraMap k A W.a₃) := by
      rw [map_add, map_add, map_mul, map_mul, map_ofNat]; rfl
    exact he.symm ▸ P.valuation_le_one _
  have hY : Yf W ∈ R := by
    refine ⟨P.valuation_le_one _, ?_⟩
    rw [h.2]
    have he : 3 * Xf W ^ 2 + 2 * i W.a₂ * Xf W + i W.a₄ - i W.a₁ * Yf W =
        j (3 * W.affineX ^ 2 + 2 * algebraMap k A W.a₂ * W.affineX + algebraMap k A W.a₄ -
          algebraMap k A W.a₁ * W.affineY) := by
      simp only [_root_.map_sub, _root_.map_add, _root_.map_mul, _root_.map_pow, map_ofNat]
      rfl
    exact he.symm ▸ P.valuation_le_one _
  have hp (p : k[X]) : j (AdjoinRoot.of W.toAffine.polynomial p) ∈ R := by
    induction p using Polynomial.induction_on' with
    | add p q h₁ h₂ => rw [map_add, map_add]; exact R.add_mem h₁ h₂
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      exact R.mul_mem (hcon c) (R.pow_mem hX n)
  apply regular_at_prime
  intro z
  obtain ⟨⟨p,q⟩, he, _⟩ := W.existsUnique_eq_add_mul_affineY z
  rw [← he, map_add, map_mul]
  exact (R.add_mem (hp p) (R.mul_mem (hp q) hY) : _ ∈ regularRing v D).2

private theorem regular_zw (h : Tangent W D) :
    let i := algebraMap W.CoordinateRingAtInfinity W.toAffine.FunctionField
    i W.zAtInfinity ∈ regularRing W.valuationAtInfinity D ∧
      i W.wAtInfinity ∈ regularRing W.valuationAtInfinity D := by
  intro i
  let v := W.valuationAtInfinity
  let x := Xf W
  let y := Yf W
  have hx : v x = exp 2 := W.valuationAtInfinity_affineX
  have hy : v y = exp 3 := W.valuationAtInfinity_affineY
  have hc (a : k) : v (algebraMap k W.toAffine.FunctionField a) ≤ 1 :=
    (constant_regular (trivial_infinity W) D a).1
  have h₂ : v 2 ≤ 1 := by simpa only [map_ofNat] using hc 2
  have h₃ : v 3 ≤ 1 := by simpa only [map_ofNat] using hc 3
  have hmul {r s : W.toAffine.FunctionField} (hr : v r ≤ 1) : v (r * s) ≤ v s := by
    rw [map_mul]; exact mul_le_of_le_one_left' hr
  have hx' : v (D x) ≤ exp 3 := by
    rw [show D x = _ from h.1]
    apply v.map_add_le
    · apply v.map_add_le
      · exact (hmul h₂).trans hy.le
      · exact (hmul (hc _)).trans (hx.le.trans (exp_le_exp.mpr (by decide)))
    · exact (hc _).trans (by rw [← exp_zero, exp_le_exp]; decide)
  have hy' : v (D y) ≤ exp 4 := by
    rw [show D y = _ from h.2]
    apply v.map_sub_le
    · apply v.map_add_le
      · apply v.map_add_le
        · refine (hmul h₃).trans ?_
          change v (x ^ 2) ≤ _
          rw [map_pow, hx, pow_two, ← exp_add]; exact le_rfl
        · apply le_trans (hmul (by rw [map_mul]; exact mul_le_one' h₂ (hc _)))
          exact hx.le.trans (exp_le_exp.mpr (by decide))
      · exact (hc _).trans (by rw [← exp_zero, exp_le_exp]; decide)
    · exact (hmul (hc _)).trans (hy.le.trans (exp_le_exp.mpr (by decide)))
  have hye : y = (i W.wAtInfinity)⁻¹ := W.algebraMap_affineY_eq
  have hxe : x = i W.zAtInfinity / i W.wAtInfinity := W.algebraMap_affineX_eq
  have hw : i W.wAtInfinity = y⁻¹ := by rw [hye, inv_inv]
  have hz : i W.zAtInfinity = x / y := by
    rw [hxe, hye, div_inv_eq_mul, div_mul_cancel₀ _ (show i W.wAtInfinity ≠ 0 from
      W.algebraMap_wAtInfinity_ne_zero)]
  rw [hz, hw]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change v (x / y) ≤ 1
    rw [v.map_div, hx, hy, ← exp_sub, ← exp_zero, exp_le_exp]; decide
  · change v (D (x / y)) ≤ 1
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_inv₀, hy]
    have h₆ : v (y * D x - x * D y) ≤ exp 6 := by
      apply v.map_sub_le
      · rw [map_mul, hy]
        exact (mul_le_mul' le_rfl hx').trans (by rw [← exp_add]; exact le_rfl)
      · rw [map_mul, hx]
        exact (mul_le_mul' le_rfl hy').trans (by rw [← exp_add]; exact le_rfl)
    exact (mul_le_mul' le_rfl h₆).trans (by
      rw [pow_two, ← exp_neg, ← exp_add, ← exp_add, ← exp_zero, exp_le_exp]; decide)
  · change v y⁻¹ ≤ 1
    rw [map_inv₀, hy, ← exp_neg, ← exp_zero, exp_le_exp]; decide
  · change v (D y⁻¹) ≤ 1
    rw [D.leibniz_inv, smul_eq_mul, map_mul, v.map_neg, map_pow, map_inv₀, hy]
    exact (mul_le_mul' le_rfl hy').trans (by
      rw [pow_two, ← exp_neg, ← exp_add, ← exp_add, ← exp_zero, exp_le_exp]; decide)

private theorem regular_chart (h : Tangent W D) (z : W.CoordinateRingAtInfinity) :
    algebraMap _ W.toAffine.FunctionField z ∈ regularRing W.valuationAtInfinity D := by
  let K := W.toAffine.FunctionField
  let B := W.CoordinateRingAtInfinity
  let i := algebraMap B K
  let j := Ideal.Quotient.mk (Ideal.span {W.polynomialAtInfinity})
  let R := regularRing W.valuationAtInfinity D
  have hc (c : k) : i (j (MvPolynomial.C c)) = algebraMap k K c := by
    change algebraMap B K (algebraMap k B c) = _
    rw [IsScalarTower.algebraMap_apply k W.toAffine.CoordinateRing K,
      ← W.awayWToFunctionField_awayYEquivAwayW_algebraMap,
      ← IsScalarTower.algebraMap_apply k W.toAffine.CoordinateRing W.AffineAwayY,
      AlgEquiv.commutes, IsScalarTower.algebraMap_apply k B W.AtInfinityAwayW]
    rfl
  have hx (n : Fin 2) : i (j (MvPolynomial.X n)) ∈ R := by
    fin_cases n
    · exact (regular_zw W h).1
    · exact (regular_zw W h).2
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change i (j p) ∈ R
  induction p using MvPolynomial.induction_on with
  | C c => rw [hc]; exact constant_regular (trivial_infinity W) D c
  | add p q hp hq => rw [map_add, map_add]; exact R.add_mem hp hq
  | mul_X p n hp => rw [map_mul, map_mul]; exact R.mul_mem hp (hx n)

private theorem regular_infinity (h : Tangent W D) : RegularDerivative W.valuationAtInfinity D := by
  apply regular_at_prime (A := W.LocalRingAtInfinity) W.placeAtInfinity
  intro z
  let B := W.CoordinateRingAtInfinity
  let K := W.toAffine.FunctionField
  let I := W.maximalIdealAtInfinity
  let i := algebraMap B K
  let j := algebraMap B W.LocalRingAtInfinity
  let l := algebraMap W.LocalRingAtInfinity K
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj I.primeCompl z
  have hv : W.valuationAtInfinity (i b) = 1 := W.valuationAtInfinity_algebraMap_of_notMem b.2
  have hn := (Valuation.ne_zero_iff _).mp (hv.trans_ne one_ne_zero)
  have heq : l z = i a / i b := by
    apply (eq_div_iff hn).mpr
    change z * j b = j a at he
    rw [show i b = l (j b) from IsScalarTower.algebraMap_apply B W.LocalRingAtInfinity K b,
      ← map_mul, he]
    exact (IsScalarTower.algebraMap_apply B W.LocalRingAtInfinity K a).symm
  change W.valuationAtInfinity (D (l z)) ≤ 1
  rw [heq]
  exact div_regular (regular_chart W h a).1 hv (regular_chart W h a).2 (regular_chart W h b).2

/-- On a smooth Weierstrass curve over algebraically closed `k`, a function is constant if bounded
at every normalised place trivial on `k` where the tangent derivation is regular. -/
theorem bounded_constant [IsAlgClosed k] [W.IsElliptic] (h : Tangent W D)
    (z : W.toAffine.FunctionField)
    (hb : ∀ v : DV W.toAffine.FunctionField, TrivialOn k v → Function.Surjective v →
      RegularDerivative v D → v z ≤ 1) : ∃ c : k, z = algebraMap k W.toAffine.FunctionField c := by
  have hD : IsDedekindDomain W.toAffine.CoordinateRing :=
    isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr
      ⟨inferInstance, fun _ hp _ => Affine.CoordinateRing.isDiscreteValuationRing_localization hp⟩
  have hf (P : HeightOneSpectrum W.toAffine.CoordinateRing) :
      P.valuation W.toAffine.FunctionField z ≤ 1 :=
    hb _ (finite_trivial W P) (P.valuation_surjective _) (regular_finite W h P)
  obtain ⟨p, hp⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one _ z hf
  have hi := hb _ (trivial_infinity W) (W.placeAtInfinity.valuation_surjective _)
    (regular_infinity W h)
  rw [← hp] at hi
  obtain ⟨c, he⟩ := W.exists_eq_algebraMap_of_valuationAtInfinity_le_one p hi
  exact ⟨c, hp.symm.trans (by rw [he, ← IsScalarTower.algebraMap_apply])⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic
