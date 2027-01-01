/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicCompare
import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionCardinality

/-!
# Products of the weight on a chord of the cubic

For a nonvertical chord or tangent `y = m*x+b` of the model, the product of the weights at the
three affine intersections, counted with multiplicity, is `(b-m*a)⁵`. We apply this identity to an
elliptic model over an algebraically closed field of characteristic other than five.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {k : Type} [Field k]

private def quadraticNorm (A B C u v w : k) :=
  A ^ 3 * w ^ 2 + A ^ 2 * B * w * v + A ^ 2 * C * (v ^ 2 - 2 * u * w) +
    A * B ^ 2 * w * u + A * B * C * (u * v - 3 * w) + A * C ^ 2 * (u ^ 2 - 2 * v) +
    B ^ 3 * w + B ^ 2 * C * v + B * C ^ 2 * u + C ^ 3

private theorem quadratic_product (A B C x y z : k) :
    (A * x ^ 2 + B * x + C) * (A * y ^ 2 + B * y + C) * (A * z ^ 2 + B * z + C) =
      quadraticNorm A B C (x + y + z) (x * y + x * z + y * z) (x * y * z) := by
  unfold quadraticNorm
  ring

private theorem weight_resultant (a m b : k) :
    quadraticNorm (a - 1 + m) (2 * a ^ 2 - a + b + (1 + a) * m) (a ^ 3 + (1 + a) * b)
      (m ^ 2 + (1 + a) * m - a) (-(2 * m * b + (1 + a) * b + a ^ 2 * m))
      (b ^ 2 + a ^ 2 * b) = (b - m * a) ^ 5 := by
  unfold quadraticNorm
  ring

private theorem weight_line (a x m b : k) :
    weight a x (m * x + b) =
      (a - 1 + m) * x ^ 2 + (2 * a ^ 2 - a + b + (1 + a) * m) * x + (a ^ 3 + (1 + a) * b) := by
  unfold weight
  ring

private theorem chord_product {a x y x' y' : k} [DecidableEq k]
    (h : (model a).toAffine.Equation x y) (h' : (model a).toAffine.Equation x' y')
    (hn : ¬(x = x' ∧ y = (model a).toAffine.negY x' y')) :
    let W := (model a).toAffine
    let m := W.slope x x' y y'
    weight a x y * weight a x' y' * weight a (W.addX x x' m) (W.negAddY x x' y m) =
      (y - m * x - m * a) ^ 5 := by
  intro W m
  let z := W.addX x x' m
  let b := y - m * x
  have hv := addPolynomial_slope h h' hn
  rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hv
  have hv₁ : x + x' + z = m ^ 2 + (1 + a) * m - a := by
    have ht : -m ^ 2 - (1 + a) * m + a = -(x + x' + z) := congrArg Cubic.b hv
    linear_combination ht
  have hv₂ : x * x' + x * z + x' * z = -(2 * m * b + (1 + a) * b + a ^ 2 * m) := by
    have ht : 2 * x * m ^ 2 + ((1 + a) * x - 2 * y - a ^ 2) * m + (-(1 + a) * y + 0) =
        x * x' + x * z + x' * z := congrArg Cubic.c hv
    dsimp only [b]
    linear_combination -ht
  have hv₃ : x * x' * z = b ^ 2 + a ^ 2 * b := by
    have ht : -x ^ 2 * m ^ 2 + (2 * x * y + a ^ 2 * x) * m - (y ^ 2 + a ^ 2 * y - 0) =
        -(x * x' * z) := congrArg Cubic.d hv
    dsimp only [b]
    linear_combination ht
  have h₁ : m * x + b = y := by dsimp only [b]; ring
  have h₂ : m * x' + b = y' := by
    by_cases hxx : x = x'
    · rw [← hxx, h₁]
      exact Y_eq_of_Y_ne h h' hxx (fun e => hn ⟨hxx, e⟩)
    · have hm : m * (x - x') = y - y' := by
        dsimp only [m]
        rw [slope_of_X_ne hxx, div_mul_cancel₀ _ (sub_ne_zero.mpr hxx)]
      dsimp only [b]
      linear_combination -hm
  have h₃ : m * z + b = W.negAddY x x' y m := by dsimp only [negAddY, z, b]; ring
  have he := quadratic_product (a - 1 + m) (2 * a ^ 2 - a + b + (1 + a) * m)
    (a ^ 3 + (1 + a) * b) x x' z
  rw [hv₁, hv₂, hv₃, weight_resultant, ← weight_line, ← weight_line, ← weight_line,
    h₁, h₂, h₃] at he
  exact he

private def pointWeight (a : k) (P : (model a).toAffine.Point) := weight a P.xc P.yc

private theorem mul_class {a : k} [DecidableEq k] (P Q : (model a).toAffine.Point)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hr : P + Q ≠ 0) (hn : (P + Q).xc ≠ -a) :
    ∃ z : k, pointWeight a P * pointWeight a Q = pointWeight a (P + Q) * z ^ 5 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some x' y' h' =>
      have hv : ¬(x = x' ∧ y = (model a).toAffine.negY x' y') := fun e =>
        hr (Point.add_of_Y_eq e.1 e.2)
      let W := (model a).toAffine
      let m := W.slope x x' y y'
      let X₀ := W.addX x x' m
      let Y₀ := W.negAddY x x' y m
      let v := weight a X₀ Y₀
      let b := y - m * x - m * a
      have he : weight a x y * weight a x' y' * v = b ^ 5 := chord_product h.1 h'.1 hv
      have hxy : W.Equation X₀ Y₀ := (equation_neg ..).mp (nonsingular_add h h' hv).1
      rw [equation_iff'] at hxy
      have h₀ : Y₀ ^ 2 + (1 + a) * X₀ * Y₀ + a ^ 2 * Y₀ - (X₀ ^ 3 + a * X₀ ^ 2) = 0 := by
        simpa only [W, model, zero_mul, add_zero] using hxy
      have hw : v * weight a X₀ (W.negY X₀ Y₀) = (-(X₀ + a)) ^ 5 := weight_neg h₀
      rw [Point.add_some hv, Point.xc_some] at hn
      have hn' : -(X₀ + a) ≠ 0 := neg_ne_zero.mpr (mt eq_neg_of_add_eq_zero_left hn)
      refine ⟨b / -(X₀ + a), ?_⟩
      rw [Point.add_some hv]
      change weight a x y * weight a x' y' = weight a X₀ (W.negY X₀ Y₀) * _
      rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hn'), ← he, ← hw]
      ring

private theorem fifth_algebra {P Q R T : k} (hP : P ≠ 0) {b c d : k}
    (hb : P * P = Q * b ^ 5) (hc : Q * Q = R * c ^ 5) (hd : R * P = T * d ^ 5) :
    ∃ z : k, z ^ 5 = T := by
  have he : P ^ 5 = T * (d * c * b ^ 2) ^ 5 := by
    calc
      _ = (P * P) ^ 2 * P := by ring
      _ = (Q * Q) * P * b ^ 10 := by rw [hb]; ring
      _ = (R * P) * c ^ 5 * b ^ 10 := by rw [hc]; ring
      _ = _ := by rw [hd]; ring
  have hn : d * c * b ^ 2 ≠ 0 := by
    intro h
    apply pow_ne_zero 5 hP
    rw [he, h, zero_pow (by decide : 5 ≠ 0), mul_zero]
  exact ⟨P / (d * c * b ^ 2), by rw [div_pow, div_eq_iff (pow_ne_zero _ hn), he]⟩

private theorem good_four [DecidableEq k] [IsAlgClosed k] (W : WeierstrassCurve k)
    [W.IsElliptic] (h₅ : (5 : k) ≠ 0) : MulGood W k 4 := by
  have hn : ∀ P : (W⁄k).Point, (4 : ℤ) • Affine.genericPoint W k ≠
      Point.baseChange k (W⁄k).FunctionField P := by
    intro P hp
    have hkill (Q : (W⁄k).Point) : (4 : ℤ) • Q = 0 := by
      have he := congrArg (Point.map (W' := W.toAffine) (transPull W k Q)) hp
      rw [map_zsmul, map_transPull_genericPoint, Point.map_baseChange, smul_add, hp,
        add_eq_left, ← map_zsmul] at he
      exact (Point.map_injective (W' := W.toAffine) (Algebra.ofId k (W⁄k).FunctionField))
        (he.trans (map_zero _).symm)
    let S := Submodule.torsionBy ℤ (W⁄k).Point (5 : ℤ)
    have hS : Subsingleton S := by
      have hz (q : S) : (q : (W⁄k).Point) = 0 := by
        have hq := (Submodule.mem_torsionBy_iff (5 : ℤ) q.val).mp q.property
        have h := hkill q.val
        rw [show (5 : ℤ) = 4 + 1 by decide, add_smul, h, zero_add, one_smul] at hq
        exact hq
      exact ⟨fun q r => Subtype.ext ((hz q).trans (hz r).symm)⟩
    have hcard : Nat.card S = 5 ^ 2 := by
      simpa only [Nat.cast_ofNat, S] using
        WeierstrassCurve.card_torsion_of_isAlgClosed (K := k) W (n := 5) (by simpa using h₅)
    have h1 : Nat.card S = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hS, inferInstance⟩
    omega
  exact ⟨by simpa only [map_zero] using hn 0, hn⟩

private theorem fifth_of_points [DecidableEq k] {W : Affine k} {a : k}
    (hw : W = (model a).toAffine) (P : W.Point)
    (hP : P ≠ 0) (hp : weight a P.xc P.yc ≠ 0)
    (hn : ∀ n : ℤ, n = 2 ∨ n = 4 ∨ n = 5 → n • P ≠ 0 ∧ (n • P).xc ≠ -a) :
    ∃ z : k, z ^ 5 = weight a ((5 : ℤ) • P).xc ((5 : ℤ) • P).yc := by
  subst W
  have h₂ := hn 2 (.inl rfl)
  have h₄ := hn 4 (.inr (.inl rfl))
  have h₅ := hn 5 (.inr (.inr rfl))
  rw [show (2 : ℤ) • P = P + P by abel] at h₂
  rw [show (4 : ℤ) • P = (P + P) + (P + P) by abel] at h₄
  rw [show (5 : ℤ) • P = (P + P) + (P + P) + P by abel] at h₅ ⊢
  obtain ⟨b, hb⟩ := mul_class P P hP hP h₂.1 h₂.2
  obtain ⟨c, hc⟩ := mul_class _ _ h₂.1 h₂.1 h₄.1 h₄.2
  obtain ⟨d, hd⟩ := mul_class _ _ h₄.1 hP h₅.1 h₅.2
  exact fifth_algebra (P := pointWeight a P) hp hb hc hd

private theorem good_two [DecidableEq k] [IsAlgClosed k] (W : WeierstrassCurve k)
    [W.IsElliptic] (h₅ : (5 : k) ≠ 0) : MulGood W k 2 := by
  have h := good_four W h₅
  have hn : ∀ P : (W⁄k).Point, (2 : ℤ) • Affine.genericPoint W k ≠
      Point.baseChange k (W⁄k).FunctionField P := by
    intro P hp
    apply h.2 ((2 : ℤ) • P)
    rw [map_zsmul, ← hp, smul_smul]
    rfl
  exact ⟨by simpa only [map_zero] using hn 0, hn⟩

/-- Over an algebraically closed field of characteristic different from five, an elliptic `model a`
admits a function-field self-embedding making `ellipticWeight a` a fifth power. -/
theorem weight_fifth_pull [IsAlgClosed k] {a : k} (hΔ : (model a).IsElliptic)
    (h₅ : (5 : k) ≠ 0) :
    ∃ (f : CubicField a →ₐ[k] CubicField a) (z : CubicField a), z ^ 5 = f (ellipticWeight a) := by
  classical
  let W := model a
  have hW : W.IsElliptic := hΔ
  let K := (W⁄k).FunctionField
  let b := algebraMap k K a
  let P := Affine.genericPoint W k
  have h5 : MulGood W k 5 := zsmul_genericPoint_good W k (by simpa using h₅)
  have hw : (W⁄K) = (model b).toAffine := by
    change WeierstrassCurve.map W (algebraMap k K) = model b
    simp only [W, model, WeierstrassCurve.map, map_add, map_pow, map_zero, map_one, b]
  have hP : P ≠ 0 := Point.some_ne_zero _
  have hp : weight b P.xc P.yc ≠ 0 := by
    intro he
    exact weight_not_fifth hΔ 0 (by rw [zero_pow (by decide : 5 ≠ 0)]; exact he.symm)
  have hn (n : ℤ) (hh : n = 2 ∨ n = 4 ∨ n = 5) : n • P ≠ 0 ∧ (n • P).xc ≠ -b := by
    have hg : MulGood W k n := by
      rcases hh with rfl | rfl | rfl
      exacts [good_two W h₅, good_four W h₅, h5]
    refine ⟨hg.1, ?_⟩
    let f := mulPull W k n hg
    have hu : f (-b) = -b := by rw [map_neg, show f b = b from f.commutes a]
    intro he
    have he' : f (genericX W k) = f (-b) := by
      rw [hu]; exact (mulPull_genericX' W k hg).trans he
    have hne : genericX W k ≠ algebraMap k K (-a) := Elliptic.Xf_ne_const (W.baseChange k) _
    rw [map_neg] at hne
    exact hne (f.injective he')
  obtain ⟨z, hz⟩ := fifth_of_points hw P hP hp hn
  let f := mulPull W k 5 h5
  refine ⟨f, z, ?_⟩
  change z ^ 5 = f (weight b (genericX W k) (genericY W k))
  have hx : f (genericX W k) = ((5 : ℤ) • P).xc := mulPull_genericX' W k h5
  have hy : f (genericY W k) = ((5 : ℤ) • P).yc := mulPull_genericY' W k h5
  simp only [weight, map_mul, map_pow, map_add, map_one, map_sub, hx, hy,
    show f b = b from f.commutes a]
  exact hz

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
