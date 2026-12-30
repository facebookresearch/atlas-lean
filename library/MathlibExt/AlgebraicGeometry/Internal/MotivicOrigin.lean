/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicDescent
public import MathlibExt.AlgebraicGeometry.Internal.MotivicCompare
public import MathlibExt.AlgebraicGeometry.Internal.MotivicWeightOrder

/-!
# The tangent derivation at the origin

For `a ≠ 0` and elliptic `model a` over an algebraically closed field, the tangent derivative of
the first coordinate is a unit at `(0,0)`. In characteristic zero, reduction there detects elements
of the kernel of the tangent derivation.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

open WithZero WeierstrassCurve Affine IsDedekindDomain Quintic

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem no_zero_at [CharZero k] (D : Derivation k K K) (v : DV K)
    (hc : TrivialOn k v) (hD : RegularDerivative v D) (x : K) (hx : v x = exp (-1))
    (hdx : v (D x) = 1) (z : K) (hz : D z = 0) (hl : v z < 1) : z = 0 := by
  by_contra hne
  have hx' := (Valuation.ne_zero_iff v).mp (hx.trans_ne exp_pos.ne')
  have he := exp_log ((Valuation.ne_zero_iff v).mpr hne)
  have hneg : (v z).log < 0 := exp_lt_exp.mp (by rw [he, exp_zero]; exact hl)
  let m := (-(v z).log - 1).toNat
  have ht : v (x ^ (m + 1)) = v z := by
    rw [map_pow, hx, ← exp_nsmul, nsmul_eq_mul, ← he]
    congr 1
    dsimp only [m]
    omega
  let r := z / x ^ (m + 1)
  have hr : v r = 1 := by
    rw [show r = _ from rfl, v.map_div, ht, div_self ((Valuation.ne_zero_iff v).mpr hne)]
  have hzr : x ^ (m + 1) * r = z := mul_div_cancel₀ _ (pow_ne_zero _ hx')
  have h₀ : x * D r = -(r * ((m+1 : ℕ) : K) * D x) := by
    rw [← hzr, D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul, Nat.add_sub_cancel, pow_succ] at hz
    apply mul_left_cancel₀ (pow_ne_zero m hx')
    linear_combination hz
  have h₁ : v (x * D r) < 1 := by
    rw [map_mul]
    apply (mul_le_of_le_one_right' (hD _ hr.le)).trans_lt
    rw [hx, ← exp_zero, exp_lt_exp]; decide
  have h₂ : v ((m+1 : ℕ) : K) = 1 := by
    have h := hc.eq_one ((m+1 : ℕ) : k) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    rwa [map_natCast] at h
  rw [h₀, v.map_neg, map_mul, map_mul, hr, h₂, hdx, one_mul, one_mul] at h₁
  exact lt_irrefl _ h₁

private theorem constants_at [CharZero k] (D : Derivation k K K) (v : DV K)
    (hc : TrivialOn k v) (hs : Function.Surjective v) (hD : RegularDerivative v D)
    (x : K) (hx : v x < 1) (hdx : v (D x) = 1)
    (hr : ∀ z : K, v z ≤ 1 → ∃ c : k, v (z - algebraMap k K c) < 1)
    (z : K) (hz : D z = 0) : ∃ c : k, z = algebraMap k K c := by
  have hx₀ : x ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hdx; exact zero_ne_one hdx
  have hlog := exp_log ((Valuation.ne_zero_iff v).mpr hx₀)
  have h₁ : (v x).log < 0 := exp_lt_exp.mp (by rw [hlog, exp_zero]; exact hx)
  have h₂ := hD.controlled hs x
  rw [hdx, ← hlog, ← exp_add, ← exp_zero, exp_le_exp] at h₂
  have he : v x = exp (-1) := hlog.symm.trans (congrArg exp (by omega))
  have hle : v z ≤ 1 := by
    by_contra! h
    have hv : v z⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have h₀ := no_zero_at D v hc hD x he hdx z⁻¹ (by rw [D.leibniz_inv, hz, smul_zero]) hv
    rw [inv_eq_zero] at h₀
    simp [h₀] at h
  obtain ⟨c, hm⟩ := hr _ hle
  exact ⟨c, sub_eq_zero.mp (no_zero_at D v hc hD x he hdx _
    (by rw [map_sub, hz, D.map_algebraMap, sub_self]) hm)⟩

private theorem residue_at {A : Type} [CommRing A] [IsDedekindDomain A] [Algebra k A]
    [Algebra A K] [IsFractionRing A K] [IsScalarTower k A K] (P : HeightOneSpectrum A)
    (i : A →ₐ[k] k) (hi : ∀ a, a ∈ P.asIdeal ↔ i a = 0) :
    ∀ z : K, P.valuation K z ≤ 1 → ∃ c : k, P.valuation K (z - algebraMap k K c) < 1 := by
  intro z hz
  obtain ⟨a,b,hb⟩ := P.exists_primeCompl_mul_eq_of_integer z hz
  let c := i a / i b
  have hne : i b ≠ 0 := mt (hi _).mpr b.property
  have hu : P.valuation K (algebraMap A K b) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact b.property
  have hm : a - algebraMap k A c * b ∈ P.asIdeal := by
    rw [hi, map_sub, map_mul, i.commutes]
    change i a - c * i b = 0
    rw [show c = _ from rfl, div_mul_cancel₀ _ hne, sub_self]
  refine ⟨c, ?_⟩
  have hlt := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) P _).mpr hm
  change P.valuation K (algebraMap A K (a - algebraMap k A c * b)) < 1 at hlt
  rw [map_sub, map_mul, ← IsScalarTower.algebraMap_apply, ← hb, ← sub_mul, map_mul, hu,
    mul_one] at hlt
  exact hlt

variable {a : k} [IsAlgClosed k]

/-- For `a ≠ 0` and elliptic `model a` over algebraically closed `k`, the tangent derivation is
regular at a normalised place trivial on `k` where `Xf` vanishes, its derivative is a unit and the
residue field consists of base scalars. -/
theorem derivative_at_origin (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    {D : Derivation k (CubicField a) (CubicField a)} (h : Tangent (model a) D) :
    ∃ v : DV (CubicField a), TrivialOn k v ∧ Function.Surjective v ∧ RegularDerivative v D ∧
      v (Xf (model a)) < 1 ∧ v (D (Xf (model a))) = 1 ∧
      ∀ z : CubicField a, v z ≤ 1 → ∃ c : k, v (z - algebraMap k (CubicField a) c) < 1 := by
  let W := model a
  let A := W.toAffine.CoordinateRing
  let K := CubicField a
  have he : W.toAffine.Equation 0 0 := by rw [equation_iff']; simp [W, model]
  let P : (W⁄k).Point := Point.some 0 0 (W.toAffine.equation_iff_nonsingular.mp he)
  have hp : P ≠ 0 := Point.some_ne_zero _
  let Q : HeightOneSpectrum A := placeOf W k P hp
  have hD : IsDedekindDomain A := isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr
    ⟨inferInstance, fun _ hn _ => CoordinateRing.isDiscreteValuationRing_localization hn⟩
  have hD' : IsDedekindDomain (W⁄k).CoordinateRing := hD
  let v := Q.valuation K
  have hc : TrivialOn k v := finite_trivial W Q
  have hx : v (Xf W) < 1 := by
    have h₁ : v.Cong (Xf W) (algebraMap k K 0) := cong_genericX W k P hp
    rwa [map_zero, Valuation.cong_zero_iff] at h₁
  have hy : v (Yf W) < 1 := by
    have h₁ : v.Cong (Yf W) (algebraMap k K 0) := cong_genericY W k P hp
    rwa [map_zero, Valuation.cong_zero_iff] at h₁
  refine ⟨v, hc, Q.valuation_surjective K, regular_finite W h Q, hx, ?_, ?_⟩
  · have h₁ : v 2 ≤ 1 := by
      rw [show (2 : K) = 1 + 1 by ring]
      exact v.map_add_le (map_one v).le (map_one v).le
    have h₂ : v (algebraMap k K W.a₁) ≤ 1 := (constant_regular hc D W.a₁).1
    have h₃ : v (algebraMap k K W.a₃) = 1 := hc.eq_one _ (pow_ne_zero 2 ha)
    rw [h.1, v.map_add_eq_of_lt_right, h₃]
    rw [h₃]
    exact v.map_add_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' h₁).trans_lt hy)
      (by rw [map_mul]; exact (mul_le_of_le_one_left' h₂).trans_lt hx)
  · let f : A →ₐ[k] k := {
      toRingHom := CoordinateRing.evalAt W k (Point.nonsingular_xc_yc hp).1
      commutes' := fun c => by
        change CoordinateRing.evalAt W k _ (CoordinateRing.mk _ (Polynomial.C (Polynomial.C c))) = _
        rw [CoordinateRing.evalAt_mk]; simp }
    exact residue_at Q f (mem_placeOf_iff W k P hp)

/-- Over algebraically closed `k` of characteristic different from five, take `a ≠ 0` with elliptic
`model a` and four distinct values `r`. If `four r t ≠ 0` has order divisible by five at every
normalised place trivial on `k`, then `t` is constant. -/
private theorem constant_multiple (ha : a ≠ 0) (hΔ : (model a).IsElliptic) (h₅ : (5 : k) ≠ 0)
    {r : Fin 4 → k} (hr' : Function.Injective r) {t : CubicField a}
    (ht : four r t ≠ 0) (hm : ∀ v : DV (CubicField a), TrivialOn k v →
      Function.Surjective v → ∃ z, v (four r t) = v z ^ 5) :
    ∃ c : k, t = algebraMap k (CubicField a) c := by
  obtain ⟨D, hX, hY⟩ := exists_tangent (model a)
  have hd : Tangent (model a) D := ⟨hX, hY⟩
  obtain ⟨v, hc, hs, hD, hx, hdx, hr⟩ := derivative_at_origin ha hΔ hd
  by_cases h : ringChar k = 0
  · have hzero : CharP k 0 := h ▸ (inferInstance : CharP k (ringChar k))
    have h₀ := CharP.charP_to_charZero k
    exact constants_at D v hc hs hD _ hx hdx hr t (derivative_zero_of_multiple _ hd hr' ht hm)
  · have hn := (Valuation.ne_zero_iff v).mp (hdx.trans_ne one_ne_zero)
    have hp : Fact (ringChar k).Prime := ⟨CharP.char_prime_of_ne_zero k h⟩
    exact constant_multiple_pos (model a) hd hn (ringChar k) h₅ hr' ht hm

/-- Over algebraically closed `k` of characteristic different from five, let `a ≠ 0` with elliptic
`model a`, and take a point `(x,y)` on it over `CubicField a`. If
`weight a x y = a * four r t ^ m * u ^ 5` for distinct values `r`, nonzero `four r t` and `u`, and
`m` coprime to five, then `t` is constant. -/
theorem constant_of_weight (ha : a ≠ 0) (hΔ : (model a).IsElliptic) (h₅ : (5 : k) ≠ 0)
    {r : Fin 4 → k} (hr : Function.Injective r) {t x y u : CubicField a}
    {m : ℕ} (hm : Nat.Coprime 5 m) (ht : four r t ≠ 0) (hu : u ≠ 0)
    (he : let b := algebraMap k (CubicField a) a
      y ^ 2 + (1 + b) * x * y + b ^ 2 * y - (x ^ 3 + b * x ^ 2) = 0)
    (hw : let b := algebraMap k (CubicField a) a
      weight b x y = b * four r t ^ m * u ^ 5) : ∃ c : k, t = algebraMap k (CubicField a) c := by
  let b := algebraMap k (CubicField a) a
  have hne : weight b x y ≠ 0 := hw.symm ▸
    mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr ha) (pow_ne_zero _ ht)) (pow_ne_zero _ hu)
  apply constant_multiple ha hΔ h₅ hr ht
  intro v hc hs
  have hb : v b = 1 := hc.eq_one a ha
  obtain ⟨d, hd⟩ := weight_value v hb he hne
  change weight b x y = b * four r t ^ m * u ^ 5 at hw
  rw [hw, map_mul, map_mul, hb, one_mul, map_pow v u] at hd
  apply extract_valuation hs hm
  refine ⟨d / u, ?_⟩
  rw [v.map_div, div_pow, eq_div_iff (pow_ne_zero _ ((Valuation.ne_zero_iff v).mpr hu))]
  exact hd

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic
