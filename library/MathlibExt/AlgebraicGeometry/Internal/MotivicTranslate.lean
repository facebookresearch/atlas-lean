/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicRigid
import Mathlib.Tactic.LinearCombination

/-!
# Translating poles on a smooth cubic

For a smooth Weierstrass curve over algebraically closed `k` with Dedekind affine coordinate ring,
translation by `-P` for a point `P ≠ 0` gives the first coordinate a pole at `P`. For nonzero
`c₄,c₆` we use translations to study `k`-automorphisms.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem le_constant {v : DV K} (hc : TrivialOn k v) (a : k) :
    v (algebraMap k K a) ≤ 1 := Valuation.IsTrivialOn.valuation_algebraMap_le_one v a

private theorem slope_pole (W : Affine k) (v : DV K) (hc : TrivialOn k v)
    {a b : k} {x y : K} (hab : W.Nonsingular a b)
    (hxy : (W.baseChange K).Equation x y) (hx : x ≠ algebraMap k K a)
    (ha : v.Cong x (algebraMap k K a)) (hb : v.Cong y (algebraMap k K b)) :
    1 < v ((y - (W.baseChange K).negY (algebraMap k K a) (algebraMap k K b)) /
      (x - algebraMap k K a)) := by
  let i := algebraMap k K
  let d := x - i a
  let m := (y - (W.baseChange K).negY (i a) (i b)) / d
  have hd : v d < 1 := ha
  have hd' : d ≠ 0 := sub_ne_zero.mpr hx
  have he : m * d = y - (-i b - i W.a₁ * i a - i W.a₃) := div_mul_cancel₀ _ hd'
  by_contra! hm
  change v m ≤ 1 at hm
  have hl {w : K} (hw : v w ≤ 1) : v (w * d) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hw) hd
  have hn : 2 * b + W.a₁ * a + W.a₃ = 0 := by
    by_contra hn
    have h₁ := hl hm
    rw [he] at h₁
    have h₂ := v.map_sub_lt h₁ (show v (y - i b) < 1 from hb)
    rw [show y - (-i b - i W.a₁ * i a - i W.a₃) - (y - i b) =
      i (2 * b + W.a₁ * a + W.a₃) by simp only [map_add, map_mul, map_ofNat]; ring] at h₂
    exact (hc.eq_one _ hn).not_lt h₂
  obtain ⟨heq, hne⟩ := (nonsingular_iff' a b).mp hab
  have hn' := hne.resolve_right (not_not.mpr hn)
  let c := W.a₁ * b - (3 * a ^ 2 + 2 * W.a₂ * a + W.a₄)
  have hmi : m * d = y - i b := by
    have h₀ := congrArg i hn
    simp only [map_add, map_mul, map_ofNat, map_zero] at h₀
    rw [he]; linear_combination h₀
  have hy : y = i b + m * d := by rw [hmi]; ring
  have hxe : x = i a + d := by dsimp [d]; ring
  have he' : i c = (d + i (3 * a + W.a₂) - m ^ 2 - i W.a₁ * m) * d := by
    have h₀ := congrArg i hn
    rw [equation_iff'] at hxy heq
    have h₁ := congrArg i heq
    rw [hxe, hy] at hxy
    change (i b + m * d) ^ 2 + i W.a₁ * (i a + d) * (i b + m * d) + i W.a₃ * (i b + m * d) -
      ((i a + d) ^ 3 + i W.a₂ * (i a + d) ^ 2 + i W.a₄ * (i a + d) + i W.a₆) = 0 at hxy
    apply mul_left_cancel₀ hd'
    simp only [c, map_add, map_mul, map_pow, map_ofNat, map_zero, map_sub] at h₀ h₁ ⊢
    linear_combination hxy - h₁ - m * d * h₀
  have hm₂ : v (m ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hm
  have hmul : v (i W.a₁ * m) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' (le_constant hc W.a₁) hm
  have ht := hl (v.map_sub_le (v.map_sub_le (v.map_add_le hd.le
    (le_constant hc (3 * a + W.a₂))) hm₂) hmul)
  rw [← he'] at ht
  exact (hc.eq_one c hn').not_lt ht

private theorem pole_addX (W : Affine k) (v : DV K) (hc : TrivialOn k v)
    {x a m : K} (hx : v x ≤ 1) (ha : v a ≤ 1) (hm : 1 < v m) :
    1 < v ((W.baseChange K).addX x a m) := by
  have hm₂ : v m < v (m ^ 2) := by
    rw [map_pow]; simpa using pow_lt_pow_right₀ hm (by decide : 1 < 2)
  have hm₁ : v ((W.baseChange K).a₁ * m) < v (m ^ 2) := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (le_constant hc W.a₁)) hm₂
  have h := hm.trans hm₂
  have sub {p q : K} (hp : 1 < v p) (hq : v q ≤ 1) : 1 < v (p - q) := by
    rw [v.map_sub_eq_of_lt_left (hq.trans_lt hp)]; exact hp
  unfold addX
  apply sub _ ha
  apply sub _ hx
  apply sub _ (le_constant hc W.a₂)
  rw [v.map_add_eq_of_lt_left hm₁]
  exact h

variable (W : WeierstrassCurve k) [W.IsElliptic]

omit [W.IsElliptic] in
/-- The first coordinate does not equal any given constant in the function field. -/
theorem Xf_ne_const (c : k) : Xf W ≠ algebraMap k W.toAffine.FunctionField c := by
  intro h
  have hh : W.valuationAtInfinity (Xf W) ≤ 1 := h ▸ le_constant (trivial_infinity W) c
  rw [Xf, valuationAtInfinity_affineX, ← exp_zero, exp_le_exp] at hh
  exact absurd hh (by decide)

variable [IsAlgClosed k] [DecidableEq k]

/-- On a smooth Weierstrass curve over algebraically closed `k` with Dedekind affine coordinate
ring, translating by `-P` for `P ≠ 0` gives the first coordinate a pole at `P`. -/
private theorem translated_pole [IsDedekindDomain (W⁄k).CoordinateRing]
    (P : (W⁄k).Point) (hP : P ≠ 0) :
    1 < (placeOf W k P hP).valuation (W⁄k).FunctionField
      (transEquiv W k (-P) (genericX W k)) := by
  classical
  let K := (W⁄k).FunctionField
  let i := algebraMap k K
  let x := genericX W k
  let y := genericY W k
  let v := (placeOf W k P hP).valuation K
  have hc : TrivialOn k v := finite_trivial (W.baseChange k) (placeOf W k P hP)
  have hx : v.Cong x (i P.xc) := cong_genericX W k P hP
  have hy : v.Cong y (i P.yc) := cong_genericY W k P hP
  have hn : x ≠ i P.xc := Xf_ne_const (W.baseChange k) P.xc
  have hh := slope_pole W.toAffine v hc (Point.nonsingular_xc_yc hP)
    (generic_equation W k) hn hx hy
  have hl := pole_addX W.toAffine v hc (hx.le_one (le_constant hc _)) (le_constant hc P.xc) hh
  rw [transEquiv_genericX, map_neg]
  cases P with
  | zero => exact (hP rfl).elim
  | some a b hab =>
    change 1 < v ((Affine.genericPoint W k + -(Point.map (Algebra.ofId k K)
      (Point.some a b hab))).xc)
    have hn' : genericX W k ≠ Algebra.ofId k K a := hn
    rw [Affine.genericPoint, Point.map_some, Point.neg_some, Point.add_some (fun h => hn' h.1),
      Point.xc_some, slope_of_X_ne hn']
    exact hl

omit [W.IsElliptic] [IsAlgClosed k] [DecidableEq k] in
private theorem has_finite_pole [IsDedekindDomain (W⁄k).CoordinateRing]
    (e : (W⁄k).FunctionField ≃ₐ[k] (W⁄k).FunctionField)
    (hn : (W.baseChange k).valuationAtInfinity (e (genericX W k)) ≤ 1) :
    ∃ P : HeightOneSpectrum (W⁄k).CoordinateRing,
      1 < P.valuation (W⁄k).FunctionField (e (genericX W k)) := by
  by_contra! h
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ h
  rw [← hz] at hn
  obtain ⟨c, hc⟩ := (W.baseChange k).exists_eq_algebraMap_of_valuationAtInfinity_le_one z hn
  rw [hc, ← IsScalarTower.algebraMap_apply, ← e.commutes] at hz
  exact Xf_ne_const (W.baseChange k) c (e.injective hz.symm)

/-- On a smooth Weierstrass curve over algebraically closed `k` with nonzero `c₄,c₆`, the image
of the first generic coordinate under a `k`-automorphism agrees with its image under some
translation. -/
private theorem translated_X (h₄ : W.c₄ ≠ 0) (h₆ : W.c₆ ≠ 0)
    (e : (W⁄k).FunctionField ≃ₐ[k] (W⁄k).FunctionField) :
    ∃ P : (W⁄k).Point, e (genericX W k) = transEquiv W k P (genericX W k) := by
  let W' := W.baseChange k
  have h₄' : W'.c₄ ≠ 0 := h₄
  have h₆' : W'.c₆ ≠ 0 := h₆
  have hΔ : W'.IsElliptic := ‹W.IsElliptic›
  have hΔ' : WeierstrassCurve.IsElliptic (W⁄k) := hΔ
  by_cases hp : 1 < W'.valuationAtInfinity (e (genericX W k))
  · refine ⟨0, ?_⟩
    rw [transEquiv_zero]
    exact fixes_X W' h₄' h₆' e hp
  have hD : IsDedekindDomain (W⁄k).CoordinateRing :=
    isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr
      ⟨inferInstance, fun _ hn _ => CoordinateRing.isDiscreteValuationRing_localization hn⟩
  obtain ⟨v, hv⟩ := has_finite_pole W e (le_of_not_gt hp)
  obtain ⟨P, hP, rfl⟩ := placeOf_surjective W k v
  let t := transEquiv W k (-P)
  have he := comap_pole W' _ t (finite_trivial W' (placeOf W k P hP))
    (HeightOneSpectrum.valuation_surjective _ _) (translated_pole W P hP)
  have ht : 1 < W'.valuationAtInfinity (t.symm (e (genericX W k))) := by
    rw [← he, t.apply_symm_apply]; exact hv
  have hfix := fixes_X W' h₄' h₆' (e.trans t.symm) ht
  exact ⟨-P, t.symm_apply_eq.mp hfix⟩

/-- On a smooth Weierstrass curve over algebraically closed `k` with nonzero `c₄,c₆`, a
`k`-automorphism acts on the generic point by a translation, possibly followed by negation. -/
private theorem translated_point (h₄ : W.c₄ ≠ 0) (h₆ : W.c₆ ≠ 0)
    (e : (W⁄k).FunctionField ≃ₐ[k] (W⁄k).FunctionField) :
    let G := genericPoint W k
    ∃ P : (W⁄k).Point, let T := Point.baseChange k (W⁄k).FunctionField P
      Point.map e.toAlgHom G = G + T ∨ Point.map e.toAlgHom G = -(G + T) := by
  intro G
  obtain ⟨P, hP⟩ := translated_X W h₄ h₆ e
  refine ⟨P, ?_⟩
  let t := transPull W k P
  have ht : Point.map t G = G + Point.baseChange k (W⁄k).FunctionField P :=
    map_transPull_genericPoint W k P
  dsimp only
  rw [← ht]
  dsimp only [G, Affine.genericPoint]
  rw [Point.map_some, Point.map_some]
  exact Point.X_eq_iff.mp hP

private theorem squares_on_point (h₄ : W.c₄ ≠ 0) (h₆ : W.c₆ ≠ 0)
    (e : (W⁄k).FunctionField ≃ₐ[k] (W⁄k).FunctionField) :
    let G := Affine.genericPoint W k
    let f := Point.map (W' := W.toAffine) e.toAlgHom
    let g := Point.map (W' := W.toAffine) (negEquiv W k).toAlgHom
    f (f G) = G ∨ f (g (f (g G))) = G := by
  intro G f g
  obtain ⟨P, hP⟩ := translated_point W h₄ h₆ e
  let T := Point.baseChange k (W⁄k).FunctionField P
  have ht : f T = T := Point.map_baseChange e.toAlgHom P
  have ht' : g T = T := Point.map_baseChange (negEquiv W k).toAlgHom P
  have hg : g G = -G := map_negEquiv_genericPoint W k
  change f G = G + T ∨ f G = -(G + T) at hP
  rcases hP with h | h
  · right
    rw [hg, map_neg, h, map_neg, map_add, hg, ht', map_neg, map_add, map_neg, h, ht]
    abel
  · left
    rw [h, map_neg, map_add, h, ht]
    abel

omit [IsAlgClosed k] [DecidableEq k] in
private theorem fixed_by_generic (f : (W⁄k).FunctionField →ₐ[k] (W⁄k).FunctionField)
    (h : Point.map f (Affine.genericPoint W k) = Affine.genericPoint W k) :
    f = AlgHom.id k _ := by
  let i := IsScalarTower.toAlgHom k (W⁄k).CoordinateRing (W⁄k).FunctionField
  have hg : f.comp i = i := by
    apply CoordinateRing.algHom_ext' (W := W)
    · have hx := congrArg Point.xc h
      rw [Point.xc_map] at hx
      exact hx
    · have hy := congrArg Point.yc h
      rw [Point.yc_map] at hy
      exact hy
  apply Affine.FunctionField.algHom_ext (W := W)
  exact RingHom.ext fun z => DFunLike.congr_fun hg z

/-- On a smooth Weierstrass curve over algebraically closed `k` with nonzero `c₄,c₆`, each function
field element is fixed by the square of the given `k`-automorphism or by the square of its
composite with negation. -/
theorem squares (h₄ : W.c₄ ≠ 0) (h₆ : W.c₆ ≠ 0)
    (e : (W⁄k).FunctionField ≃ₐ[k] (W⁄k).FunctionField) (z : (W⁄k).FunctionField) :
    e (e z) = z ∨ e (negEquiv W k (e (negEquiv W k z))) = z := by
  rcases squares_on_point W h₄ h₆ e with h | h
  · rw [Point.map_map] at h
    exact .inl (DFunLike.congr_fun (fixed_by_generic W _ h) z)
  · rw [Point.map_map, Point.map_map, Point.map_map] at h
    exact .inr (DFunLike.congr_fun (fixed_by_generic W _ h) z)

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic
