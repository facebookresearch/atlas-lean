/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PoleOrderAtInfinity
public import MathlibExt.AlgebraicGeometry.EllipticCurve.CoordinateRingDVR
public import Mathlib.RingTheory.DedekindDomain.Dvr
import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyPullback

/-!
# Recognising the place at infinity

A normalised discrete valuation trivial on `k` with a pole of the first coordinate equals the
valuation at infinity. For a smooth Weierstrass curve over algebraically closed `k`, a
`k`-automorphism preserving this pole sends the two affine coordinates into the affine coordinate
ring.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

open WeierstrassCurve Polynomial WithZero

variable {k K : Type} [Field k] [Field K]

/-- Discrete valuations in multiplicative notation. -/
abbrev DV (K : Type) [Field K] := Valuation K (WithZero (Multiplicative ℤ))

/-- The image of the first affine coordinate. -/
abbrev Xf (W : WeierstrassCurve k) :=
  algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField W.affineX

/-- The image of the second affine coordinate. -/
abbrev Yf (W : WeierstrassCurve k) :=
  algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField W.affineY

/-- Being trivial on the nonzero constants. -/
abbrev TrivialOn (k : Type) [Field k] [Algebra k K] (v : DV K) : Prop := v.IsTrivialOn k

private theorem le_const [Algebra k K] {v : DV K} (hc : TrivialOn k v) (c : k) :
    v (algebraMap k K c) ≤ 1 := Valuation.IsTrivialOn.valuation_algebraMap_le_one v c

private theorem equation (W : WeierstrassCurve k) :
    let i := algebraMap k W.toAffine.FunctionField
    let x := Xf W
    let y := Yf W
    y * (y + (i W.a₁ * x + i W.a₃)) = x ^ 3 + (i W.a₂ * x ^ 2 + (i W.a₄ * x + i W.a₆)) := by
  intro i x y
  rw [mul_add, ← pow_two, mul_comm y, add_mul, ← add_assoc, ← add_assoc, ← add_assoc]
  exact sub_eq_zero.mp ((Affine.equation_iff' _ _).mp (Affine.generic_equation W k))

private theorem quad_pole (v : DV K) {x y a b c d e : K}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1) (hd : v d ≤ 1) (he : v e ≤ 1)
    (h : y * (y + (a * x + c)) = x ^ 3 + (b * x ^ 2 + (d * x + e)))
    (hp : 1 < v x ∨ 1 < v y) : 1 < v x ∧ v y ^ 2 = v x ^ 3 := by
  have hl (t : WithZero (Multiplicative ℤ)) (ht : 1 ≤ t) (hxt : v x ≤ t) :
      v (a * x + c) ≤ t ∧ v (b * x ^ 2 + (d * x + e)) ≤ t ^ 2 := by
    have hm : ∀ u w : K, v u ≤ 1 → v (u * w) ≤ v w := by
      intro u w hu
      rw [map_mul]
      exact mul_le_of_le_one_left' hu
    have ht' : t ≤ t ^ 2 := by simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ 2)
    exact ⟨v.map_add_le ((hm _ _ ha).trans hxt) (hc.trans ht),
      v.map_add_le ((hm _ _ hb).trans (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hxt _))
        ((v.map_add_le ((hm _ _ hd).trans hxt) (he.trans ht)).trans ht')⟩
  have hh := congrArg v h
  rw [map_mul] at hh
  have hx : 1 < v x := by
    by_contra! hnx
    have hy := hp.resolve_left hnx.not_gt
    obtain ⟨hu, hw⟩ := hl 1 le_rfl hnx
    rw [one_pow] at hw
    rw [v.map_add_eq_of_lt_left (hu.trans_lt hy)] at hh
    have h₃ : v (x ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hnx
    exact (one_lt_mul_of_lt_of_le hy hy.le).not_ge (hh.le.trans (v.map_add_le h₃ hw))
  obtain ⟨hu, hw⟩ := hl (v x) hx.le le_rfl
  have hlt : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by decide)
  rw [v.map_add_eq_of_lt_left (hw.trans_lt (by rw [map_pow]; exact hlt)), map_pow] at hh
  have hy : v x < v y := by
    by_contra! hny
    have hle := mul_le_mul' hny (v.map_add_le hny hu)
    rw [hh, ← pow_two] at hle
    exact hlt.not_ge hle
  rw [v.map_add_eq_of_lt_left (hu.trans_lt hy), ← pow_two] at hh
  exact ⟨hx, hh⟩

variable (W : WeierstrassCurve k) (v : DV W.toAffine.FunctionField)

/-- For a valuation trivial on `k`, regularity of the first coordinate implies regularity of the
second. -/
private theorem regular_y (hc : TrivialOn k v) (hx : v (Xf W) ≤ 1) : v (Yf W) ≤ 1 := by
  by_contra! hy
  exact hx.not_gt (quad_pole v (le_const hc W.a₁) (le_const hc W.a₂) (le_const hc W.a₃)
    (le_const hc W.a₄) (le_const hc W.a₆) (equation W) (.inr hy)).1

private theorem pole_orders (hc : TrivialOn k v) (hx : 1 < v (Xf W)) :
    ∃ m : ℕ, 0 < m ∧ v (Xf W) = exp (2 * (m : ℤ)) ∧ v (Yf W) = exp (3 * (m : ℤ)) := by
  have he := (quad_pole v (le_const hc W.a₁) (le_const hc W.a₂) (le_const hc W.a₃)
    (le_const hc W.a₄) (le_const hc W.a₆) (equation W) (.inl hx)).2
  have hx' := (zero_lt_one.trans hx).ne'
  have hy' : v (Yf W) ≠ 0 := by
    intro h
    exact pow_ne_zero 3 hx' (by rw [← he, h, zero_pow (by decide : 2 ≠ 0)])
  let r := (v (Xf W)).log
  let s := (v (Yf W)).log
  have h₁ : v (Xf W) = exp r := (exp_log hx').symm
  have h₂ : v (Yf W) = exp s := (exp_log hy').symm
  rw [h₁, h₂, ← exp_nsmul, ← exp_nsmul, exp_injective.eq_iff, nsmul_eq_mul,
    nsmul_eq_mul] at he
  rw [h₁, ← exp_zero, exp_lt_exp] at hx
  norm_num at he
  refine ⟨(s - r).toNat, by omega, h₁.trans ?_, h₂.trans ?_⟩ <;> congr 1 <;> omega

private theorem pole_scale (hc : TrivialOn k v) {m : ℕ} (hm : 0 < m)
    (hx : v (Xf W) = exp (2 * (m : ℤ))) (hy : v (Yf W) = exp (3 * (m : ℤ)))
    (z : W.toAffine.CoordinateRing) :
    v (algebraMap _ W.toAffine.FunctionField z) =
      W.valuationAtInfinity (algebraMap _ W.toAffine.FunctionField z) ^ m := by
  let j := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
  let g := j.comp (AdjoinRoot.of W.toAffine.polynomial)
  have hC : ∀ c : k, c ≠ 0 → v (g (C c)) = 1 := hc.eq_one
  have hv (p : k[X]) (hp : p ≠ 0) : v (g p) = exp (2 * (p.natDegree : ℤ) * m) := by
    have h := valuation_map_polynomial v g hC (k := 2 * (m : ℤ)) hx (by omega) hp
    rw [h]; congr 1; ring
  obtain ⟨⟨p,q⟩, h, _⟩ := W.existsUnique_eq_add_mul_affineY z
  dsimp only at h
  rw [← h, W.valuationAtInfinity_add_mul_affineY]
  change v (j _) = _
  rw [_root_.map_add, _root_.map_mul]
  change v (g p + g q * Yf W) = _
  by_cases hq : q = 0
  · rw [hq, map_zero, zero_mul, add_zero, ite_eq_left rfl, max_eq_left zero_le]
    by_cases hp : p = 0
    · rw [hp, map_zero, map_zero, ite_eq_left rfl, zero_pow hm.ne']
    · rw [hv p hp, ite_eq_right hp, ← exp_nsmul, nsmul_eq_mul, mul_comm (m : ℤ)]
  have hqy : v (g q * Yf W) = exp ((2 * (q.natDegree : ℤ) + 3) * m) := by
    rw [map_mul, hv q hq, hy, ← exp_add, add_mul]
  rw [ite_eq_right hq]
  by_cases hp : p = 0
  · rw [hp, map_zero, zero_add, ite_eq_left rfl, max_eq_right zero_le, hqy,
      ← exp_nsmul, nsmul_eq_mul, mul_comm (m : ℤ)]
  rw [ite_eq_right hp]
  have hlt (a b : ℤ) (h : a < b) : exp (a * (m : ℤ)) < exp (b * (m : ℤ)) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_right h (by omega))
  rcases lt_or_gt_of_ne (show 2 * (p.natDegree : ℤ) ≠ 2 * (q.natDegree : ℤ) + 3 by omega) with h | h
  · rw [v.map_add_eq_of_lt_right (by rw [hv p hp, hqy]; exact hlt _ _ h), hqy,
      max_eq_right (exp_lt_exp.mpr h).le, ← exp_nsmul, nsmul_eq_mul, mul_comm (m : ℤ)]
  · rw [v.map_add_eq_of_lt_left (by rw [hv p hp, hqy]; exact hlt _ _ h), hv p hp,
      max_eq_left (exp_lt_exp.mpr h).le, ← exp_nsmul, nsmul_eq_mul, mul_comm (m : ℤ)]

/-- A normalised discrete valuation trivial on `k` with a pole of the first coordinate is the one
at infinity. -/
private theorem pole_unique (hc : TrivialOn k v) (hs : Function.Surjective v) (hx : 1 < v (Xf W)) :
    v = W.valuationAtInfinity := by
  obtain ⟨m, hm, h₁, h₂⟩ := pole_orders W v hc hx
  have he (w : W.toAffine.FunctionField) : v w = W.valuationAtInfinity w ^ m := by
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective W.toAffine.CoordinateRing w
    rw [Valuation.map_div, Valuation.map_div, div_pow, pole_scale W v hc hm h₁ h₂ p,
      pole_scale W v hc hm h₁ h₂ q]
  obtain ⟨z, hz⟩ := hs (exp 1)
  have hn : W.valuationAtInfinity z ≠ 0 := by
    intro h
    rw [he, h, zero_pow hm.ne'] at hz
    exact exp_pos.ne hz
  rw [he, ← exp_log hn, ← exp_nsmul, exp_injective.eq_iff, nsmul_eq_mul] at hz
  have hu : m = 1 := by
    have h := Int.eq_one_of_dvd_one (show 0 ≤ (m : ℤ) by omega) (dvd_of_mul_right_eq _ hz)
    exact_mod_cast h
  ext z
  rw [he, hu, pow_one]

/-- The two generic coordinates transformed by a `k`-automorphism satisfy the same Weierstrass
equation. -/
theorem image_equation (e : W.toAffine.FunctionField ≃ₐ[k] W.toAffine.FunctionField) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Equation (e (Xf W)) (e (Yf W)) :=
  Affine.Equation.baseChange (W := W.toAffine) e.toAlgHom
    (WeierstrassCurve.Affine.generic_equation W k)

open IsDedekindDomain

/-- The valuation at infinity has value one on nonzero constants. -/
theorem trivial_infinity : TrivialOn k W.valuationAtInfinity :=
  WeierstrassCurve.isTrivialOn_valuationAtInfinity W

/-- A valuation trivial on `k` remains trivial on `k` after pullback by a `k`-automorphism. -/
private theorem trivial_comap {v : DV K} [Algebra k K] (hv : TrivialOn k v) (e : K ≃ₐ[k] K) :
    TrivialOn k (v.comap e.toRingEquiv.toRingHom) := by
  constructor
  intro a ha
  change v (e (algebraMap k K a)) = 1
  rw [e.commutes, hv.eq_one a ha]

/-- For a normalised valuation trivial on `k`, a pole of the transformed first coordinate
identifies its pullback under the `k`-automorphism with the valuation at infinity. -/
theorem comap_pole (e : W.toAffine.FunctionField ≃ₐ[k] W.toAffine.FunctionField)
    (hc : TrivialOn k v) (hs : Function.Surjective v) (hx : 1 < v (e (Xf W))) :
    ∀ z, v (e z) = W.valuationAtInfinity z := by
  have h := pole_unique W _ (trivial_comap hc e) (hs.comp e.surjective) hx
  exact fun z => DFunLike.congr_fun h z

/-- If a `k`-automorphism sends `Xf W` to a function with a pole at infinity, it preserves
the valuation at infinity. -/
theorem fixes_infinity (e : W.toAffine.FunctionField ≃ₐ[k] W.toAffine.FunctionField)
    (hx : 1 < W.valuationAtInfinity (e (Xf W))) :
    ∀ z, W.valuationAtInfinity (e z) = W.valuationAtInfinity z :=
  comap_pole W _ e (trivial_infinity W) (HeightOneSpectrum.valuation_surjective _ _) hx

/-- If the affine coordinate ring of `W` is Dedekind, the valuation of each of its height-one
primes is trivial on `k`. -/
theorem finite_trivial [IsDedekindDomain W.toAffine.CoordinateRing]
    (P : HeightOneSpectrum W.toAffine.CoordinateRing) :
    TrivialOn k (P.valuation W.toAffine.FunctionField) :=
  HeightOneSpectrum.instIsTrivialOnWithZeroMultiplicativeIntValuation P k

/-- For a smooth Weierstrass curve over algebraically closed `k`, if the image of `Xf W` under a
`k`-automorphism has a pole at infinity, the images of both coordinates have affine polynomial
representatives. -/
theorem affine_images [IsAlgClosed k] [W.IsElliptic]
    (e : W.toAffine.FunctionField ≃ₐ[k] W.toAffine.FunctionField)
    (hx : 1 < W.valuationAtInfinity (e (Xf W))) :
    let i := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
    ∃ x y, i x = e (Xf W) ∧ i y = e (Yf W) := by
  intro i
  have hD : IsDedekindDomain W.toAffine.CoordinateRing :=
    isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr
      ⟨inferInstance, fun _ hp _ => Affine.CoordinateRing.isDiscreteValuationRing_localization hp⟩
  have hle (P : HeightOneSpectrum W.toAffine.CoordinateRing) :
      P.valuation W.toAffine.FunctionField (e (Xf W)) ≤ 1 := by
    by_contra! h
    have he := comap_pole W _ e (finite_trivial W P) (HeightOneSpectrum.valuation_surjective _ P) h
    have hh := (he (e.symm (Xf W))).trans (fixes_infinity W e hx (e.symm (Xf W))).symm
    rw [e.apply_symm_apply] at hh
    have hle' : P.valuation W.toAffine.FunctionField (Xf W) ≤ 1 := P.valuation_le_one _
    rw [hh, Xf, valuationAtInfinity_affineX, ← exp_zero, exp_le_exp] at hle'
    exact absurd hle' (by decide)
  have hle' (P : HeightOneSpectrum W.toAffine.CoordinateRing) :
      P.valuation W.toAffine.FunctionField (e (Yf W)) ≤ 1 :=
    regular_y W _ (trivial_comap (finite_trivial W P) e) (hle P)
  obtain ⟨x, hx'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ hle
  obtain ⟨y, hy'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ hle'
  exact ⟨x, y, hx', hy'⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic
