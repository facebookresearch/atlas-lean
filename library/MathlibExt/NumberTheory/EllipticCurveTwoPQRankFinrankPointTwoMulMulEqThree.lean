/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.EllipticCurveTwoPQRank
public import MathlibExt.NumberTheory.Padics.MultivariableHensel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank bounds for curves `y² = x³ - 2pqx`

Let `r` be a positive integer such that `p = 272r² + 120r + 9` and `q = 2p + 9` are prime. We
prove `MetaMathlibExt.finrank_point_two_mul_mul_eq_three`: if the rank of the rational point group
of `E : y² = x³ - 2pqx` is odd, then it equals three.

The proof bounds the index of `2E(ℚ)` from both sides. The square class of the `x`-coordinate
gives a homomorphism `α` to `ℚˣ / (ℚˣ)²` whose image has at most eight elements. On its kernel,
the square classes of the companion curve `y² = x³ + 8pqx`, taken modulo `2pq`, give a second
homomorphism with at most two values and kernel `2E(ℚ)`. So the index is at most `16`. The points
`(q, 3q)`, `(-2p, 6p)`, `(0, 0)` and a point with `x`-coordinate `((68r + 15) / 2)²` show that the
index is at least `8`. The `2`-primary torsion of `E(ℚ)` is `{O, (0, 0)}`, so the index is
`2 ^ (rank + 1)`.

For arbitrary distinct odd primes the same two descent steps have at most sixteen and four
values, respectively. This gives rank at most five, independently of the Legendre symbol, and
proves `MetaMathlibExt.finrank_point_two_mul_mul_eq_one_or_three_or_five` under oddness.
-/

namespace MetaMathlibExt.finrank_point_two_mul_mul_eq_three

open WeierstrassCurve TwoPQDescent

private lemma rep_lengths {p q : ℕ} (hp : p % 8 = 1) (hq : q % 8 = 3) :
    (originalReps p q).length ≤ 4 ∧ (dualReps p q).length ≤ 2 := by
  have hp' := (ZMod.natCast_eq_natCast_iff' p 1 8).mpr hp
  have hq' := (ZMod.natCast_eq_natCast_iff' q 3 8).mpr hq
  simp only [originalReps, signedFactors, dualReps, List.filter_cons, List.filter_nil,
    admissible, Int.cast_one, Int.cast_mul, Int.cast_neg, Int.cast_natCast, hp', hq']
  exact of_decide_eq_true rfl

/-! ### The second descent map on the kernel of `α` -/

-- For `(s ^ 2, Y)` on `y² = x³ - Dx`, this is the `x`-coordinate of a point over it on
-- `y² = x³ + 4Dx`; changing the sign of `s` replaces it by `4D` divided by it.
private noncomputable def xd (s Y : ℚ) : ℚ := 2 * (s ^ 2 + Y / s)

private lemma xd_aux {D s Y : ℚ} (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    (Y / s) ^ 2 = s ^ 4 - D := by
  unfold OnCurve at hY
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hs), hY]
  ring

private lemma xd_mul_neg {D s Y : ℚ} (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    xd s Y * xd (-s) Y = 4 * D := by
  have h := xd_aux hs hY
  unfold xd
  rw [div_neg]
  linear_combination -4 * h

private lemma xd_quad {D s Y : ℚ} (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    xd s Y ^ 2 - 4 * s ^ 2 * xd s Y + 4 * D = 0 := by
  have h := xd_aux hs hY
  unfold xd
  linear_combination 4 * h

private lemma xd_ne_zero {D s Y : ℚ} (hD : D ≠ 0) (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    xd s Y ≠ 0 := by
  intro h0
  have h := xd_quad hs hY
  rw [h0] at h
  exact hD (by linear_combination h / 4)

private lemma xd_onCurve {D s Y : ℚ} (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    OnCurve (4 * D) (xd s Y) (2 * s * xd s Y) := by
  have h := xd_quad hs hY
  unfold OnCurve
  linear_combination -xd s Y * h

private lemma squareClass_four_mul {D : ℚ} (hD : D ≠ 0) :
    squareClass (4 * D) = squareClass D := by
  rw [show 4 * D = D * 2 ^ 2 by ring]
  exact squareClass_mul_sq hD two_ne_zero

private lemma xd_class_neg {D s Y : ℚ} (hD : D ≠ 0) (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    squareClass (xd (-s) Y) = squareClass (xd s Y) * squareClass D := by
  have hY' : OnCurve (-D) ((-s) ^ 2) Y := by rwa [neg_sq]
  have h1 := xd_ne_zero hD hs hY
  have h2 := xd_ne_zero hD (neg_ne_zero.mpr hs) hY'
  have hm := congrArg squareClass (xd_mul_neg hs hY)
  rw [squareClass_mul h1 h2, squareClass_four_mul hD] at hm
  rw [← hm, ← mul_assoc, squareClasses_mul_self, one_mul]

private lemma class_pm {D s Y : ℚ} (hD : D ≠ 0) (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y)
    (h : squareClass (xd s Y) = 1 ∨ squareClass (xd (-s) Y) = 1) :
    (squareClass (xd s Y) = 1 ∨ squareClass (xd s Y) = squareClass D) ∧
      (squareClass (xd (-s) Y) = 1 ∨ squareClass (xd (-s) Y) = squareClass D) := by
  have hn := xd_class_neg hD hs hY
  rcases h with h | h
  · rw [hn, h, one_mul]
    exact ⟨.inl rfl, .inr rfl⟩
  · refine ⟨.inr ?_, .inl h⟩
    rw [h] at hn
    calc squareClass (xd s Y)
        = squareClass (xd s Y) * (squareClass D * squareClass D) := by
          rw [squareClasses_mul_self, mul_one]
      _ = squareClass (xd s Y) * squareClass D * squareClass D := by rw [mul_assoc]
      _ = squareClass D := by rw [← hn, one_mul]

-- Inverting the companion coordinate only changes its class by the factor `2pq`.
private lemma class_xd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    {s Y : ℚ} (hs : s ≠ 0) (hY : OnCurve (-(2 * p * q : ℚ)) (s ^ 2) Y) :
    ∃ d ∈ dualReps p q, squareClass (xd s Y) = squareClass (d : ℚ) ∨
      squareClass (xd s Y) = squareClass (d : ℚ) * squareClass (2 * p * q : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hD : (2 * p * q : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hp0) hq0
  have h8 : (8 * p * q : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp0) hq0
  have hX := xd_ne_zero hD hs hY
  have hc : OnCurve (8 * p * q) (xd s Y) (2 * s * xd s Y) := by
    have := xd_onCurve hs hY
    rwa [show (4 * (2 * p * q : ℚ)) = 8 * p * q by ring] at this
  have h8D : squareClass (8 * p * q : ℚ) = squareClass (2 * p * q : ℚ) := by
    rw [show (8 * p * q : ℚ) = 4 * (2 * p * q) by ring]
    exact squareClass_four_mul hD
  obtain ⟨d, t, hd, hdt⟩ := dual_squares hp hq hp2 hq2 hX hc
  have hdt0 : (d : ℚ) * t ^ 2 ≠ 0 := by
    rcases hdt with h | h
    · exact h ▸ hX
    · exact h ▸ div_ne_zero h8 hX
  have hd0 := left_ne_zero_of_mul hdt0
  have ht : t ≠ 0 := fun h ↦ hdt0 (by simp [h])
  refine ⟨d, hd, ?_⟩
  rcases hdt with hdt | hdt
  · exact .inl (by rw [hdt, squareClass_mul_sq hd0 ht])
  · right
    have hh := congrArg squareClass hdt
    rw [squareClass_div h8 hX, squareClass_mul_sq hd0 ht, h8D] at hh
    rw [mul_comm, ← hh, ← mul_assoc, squareClasses_mul_self, one_mul]

private lemma negY_ne {B x y : ℚ} (hy : y ≠ 0) : y ≠ (Curve B).toAffine.negY x y := by
  intro hn
  have hh : y = -y := by simpa [Affine.negY] using hn
  exact hy (by linarith)

private lemma xRep_double {B x y : ℚ} (h : (Curve B).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    (Affine.Point.some x y h + Affine.Point.some x y h).xRep =
      ![(x ^ 2 - B) ^ 2 / (4 * y ^ 2), 1] := by
  rw [Affine.Point.xRep_add_self_of_Y_ne h (negY_ne hy)]
  have hxy := equation_iff.mp h.1
  change y ^ 2 = x * (x ^ 2 + B) at hxy
  congr 1
  have hnum : x ^ 4 - (Curve B).toAffine.b₄ * x ^ 2 - 2 * (Curve B).toAffine.b₆ * x -
      (Curve B).toAffine.b₈ = (x ^ 2 - B) ^ 2 := by
    simp [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hden : 4 * x ^ 3 + (Curve B).toAffine.b₂ * x ^ 2 + 2 * (Curve B).toAffine.b₄ * x +
      (Curve B).toAffine.b₆ = 4 * y ^ 2 := by
    simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination -4 * hxy
  rw [hnum, hden]

private lemma isDouble_of {B : ℚ} (hB : B ≠ 0) {X Y : ℚ}
    (hXY : (Curve B).toAffine.Nonsingular X Y) {x y : ℚ} (hy : y ≠ 0) (hxy : OnCurve B x y)
    (he : X = (x ^ 2 - B) ^ 2 / (4 * y ^ 2)) :
    Affine.Point.some X Y hXY ∈ (nsmulAddMonoidHom 2).range := by
  have hns := nonsingular_of_onCurve hB hxy
  have hd := xRep_double hns hy
  rw [← he] at hd
  rcases Affine.Point.xRep_eq_xRep_iff.mp ((Affine.Point.xRep_some hXY).trans hd.symm) with
    he | he
  · exact ⟨Affine.Point.some x y hns, by simpa [two_nsmul] using he.symm⟩
  · exact ⟨-Affine.Point.some x y hns, by simpa [two_nsmul] using he.symm⟩

-- A square companion coordinate gives an explicit half of the point.
private lemma half_of_xd {D s Y : ℚ} (hD : D ≠ 0) (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y)
    (hsq : IsSquare (xd s Y)) :
    ∃ x y : ℚ, y ≠ 0 ∧ OnCurve (-D) x y ∧ s ^ 2 = (x ^ 2 - -D) ^ 2 / (4 * y ^ 2) := by
  obtain ⟨t, ht⟩ := hsq
  have hq := xd_quad hs hY
  rw [ht] at hq
  have hk : t ^ 2 * (t ^ 2 - 4 * s ^ 2) = -4 * D := by linear_combination hq
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hD (by linear_combination hk / 4)
  have h2 : t + 2 * s ≠ 0 := by
    intro h0
    rw [show t = -2 * s by linear_combination h0] at hk
    exact hD (by linear_combination hk / 4)
  have hx0 : t * (t + 2 * s) / 2 ≠ 0 := div_ne_zero (mul_ne_zero ht0 h2) two_ne_zero
  refine ⟨t * (t + 2 * s) / 2, t * (t * (t + 2 * s) / 2), mul_ne_zero ht0 hx0, ?_, ?_⟩
  · unfold OnCurve
    linear_combination (t * (t + 2 * s) / 2 / 4) * hk
  · rw [eq_div_iff (mul_ne_zero four_ne_zero (pow_ne_zero 2 (mul_ne_zero ht0 hx0)))]
    linear_combination
      (-((t * (t + 2 * s) / 2) ^ 2 + D + 2 * s * t * (t * (t + 2 * s) / 2)) / 4) * hk

private lemma mem_two_of_class {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {X Y : ℚ}
    (hXY : (Curve (-(2 * p * q : ℚ))).toAffine.Nonsingular X Y) {s : ℚ} (hs : s ≠ 0)
    (hX : X = s ^ 2)
    (hc : squareClass (xd s Y) = 1 ∨ squareClass (xd s Y) = squareClass (2 * p * q : ℚ)) :
    Affine.Point.some X Y hXY ∈ (nsmulAddMonoidHom 2).range := by
  have hD : (2 * p * q : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Nat.cast_ne_zero.mpr hp.ne_zero)) (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hcurve : ∀ s' : ℚ, s' ^ 2 = X → OnCurve (-(2 * p * q : ℚ)) (s' ^ 2) Y := by
    intro s' hs'
    rw [hs']
    exact equation_iff.mp hXY.1
  have key : ∀ s' : ℚ, s' ≠ 0 → s' ^ 2 = X → squareClass (xd s' Y) = 1 →
      Affine.Point.some X Y hXY ∈ (nsmulAddMonoidHom 2).range := by
    intro s' hs' hs'X h1
    have hY := hcurve s' hs'X
    obtain ⟨x, y, hy, hxy, he⟩ := half_of_xd hD hs' hY
      ((squareClass_eq_one (xd_ne_zero hD hs' hY)).mp h1)
    exact isDouble_of (neg_ne_zero.mpr hD) hXY hy hxy (hs'X.symm.trans he)
  rcases hc with hc | hc
  · exact key s hs hX.symm hc
  · refine key (-s) (neg_ne_zero.mpr hs) (by rw [neg_sq, hX]) ?_
    rw [xd_class_neg hD hs (hcurve s hX.symm), hc, squareClasses_mul_self]

private lemma class_combine {a d x y : SquareClasses} (hx : x = a ∨ x = a * d)
    (hy : y = a ∨ y = a * d) : x * y = 1 ∨ x * y = d := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
  · exact .inl (squareClasses_mul_self a)
  · exact .inr (by rw [← mul_assoc, squareClasses_mul_self, one_mul])
  · exact .inr (by rw [mul_comm a d, mul_assoc, squareClasses_mul_self, mul_one])
  · exact .inl (by rw [mul_mul_mul_comm, squareClasses_mul_self, squareClasses_mul_self, one_mul])

private lemma xd_factor {l s₁ s₂ s₃ y : ℚ} (hs : s₁ ≠ 0) (hy : y = l * s₁ ^ 2 + s₁ * s₂ * s₃)
    (hl : l ^ 2 = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) :
    xd s₁ y = (l + s₁ - s₂ + s₃) * (l + s₁ + s₂ - s₃) := by
  have h1 : y / s₁ = l * s₁ + s₂ * s₃ := by
    rw [div_eq_iff hs, hy]
    ring
  unfold xd
  rw [h1]
  linear_combination -hl

-- For three points on a line, with square roots of the `x`-coordinates chosen so that their
-- product is the intercept, the three companion coordinates multiply to a square.
private lemma secant_class {D l s₁ s₂ s₃ y₁ y₂ y₃ : ℚ} (hD : D ≠ 0) (hs₁ : s₁ ≠ 0)
    (hs₂ : s₂ ≠ 0) (hs₃ : s₃ ≠ 0) (h₁ : OnCurve (-D) (s₁ ^ 2) y₁)
    (h₂ : OnCurve (-D) (s₂ ^ 2) y₂) (h₃ : OnCurve (-D) (s₃ ^ 2) y₃)
    (hy₁ : y₁ = l * s₁ ^ 2 + s₁ * s₂ * s₃) (hy₂ : y₂ = l * s₂ ^ 2 + s₁ * s₂ * s₃)
    (hy₃ : y₃ = l * s₃ ^ 2 + s₁ * s₂ * s₃) (hl : l ^ 2 = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) :
    squareClass (xd s₃ y₃) = squareClass (xd s₁ y₁) * squareClass (xd s₂ y₂) := by
  have e₁ : xd s₁ y₁ = (l + s₁ - s₂ + s₃) * (l + s₁ + s₂ - s₃) := xd_factor hs₁ hy₁ hl
  have e₂ : xd s₂ y₂ = (l - s₁ + s₂ + s₃) * (l + s₁ + s₂ - s₃) := by
    rw [xd_factor (s₁ := s₂) (s₂ := s₁) (s₃ := s₃) hs₂ (by rw [hy₂]; ring) (by rw [hl]; ring)]
    ring
  have e₃ : xd s₃ y₃ = (l - s₁ + s₂ + s₃) * (l + s₁ - s₂ + s₃) := by
    rw [xd_factor (s₁ := s₃) (s₂ := s₁) (s₃ := s₂) hs₃ (by rw [hy₃]; ring) (by rw [hl]; ring)]
    ring
  have n₁ := xd_ne_zero hD hs₁ h₁
  have n₂ := xd_ne_zero hD hs₂ h₂
  have n₃ := xd_ne_zero hD hs₃ h₃
  rw [e₁] at n₁
  rw [e₂] at n₂
  rw [e₃] at n₃
  have hc : l + s₁ + s₂ - s₃ ≠ 0 := right_ne_zero_of_mul n₁
  rw [e₁, e₂, e₃, ← squareClass_mul n₁ n₂, ← squareClass_mul_sq n₃ hc]
  congr 1
  ring

private lemma secant_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {s₁ s₂ y₁ y₂ l x₃ y₃ : ℚ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (h₁ : OnCurve (-(2 * p * q : ℚ)) (s₁ ^ 2) y₁) (h₂ : OnCurve (-(2 * p * q : ℚ)) (s₂ ^ 2) y₂)
    (hns₃ : (Curve (-(2 * p * q : ℚ))).toAffine.Nonsingular x₃ y₃)
    (hl : l * (s₁ ^ 2 - s₂ ^ 2) = y₁ - y₂) (hx₃' : x₃ = l ^ 2 - s₁ ^ 2 - s₂ ^ 2)
    (hy₃ : y₃ = l * (x₃ - s₁ ^ 2) + y₁) (hid : s₁ ^ 2 * s₂ ^ 2 * x₃ = (y₁ - l * s₁ ^ 2) ^ 2)
    {a : SquareClasses} (c₁ : squareClass (xd s₁ y₁) = a ∨
      squareClass (xd s₁ y₁) = a * squareClass (2 * p * q : ℚ))
    (c₂ : squareClass (xd s₂ y₂) = a ∨
      squareClass (xd s₂ y₂) = a * squareClass (2 * p * q : ℚ)) :
    Affine.Point.some x₃ y₃ hns₃ ∈ (nsmulAddMonoidHom 2).range := by
  have hD : (2 * p * q : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Nat.cast_ne_zero.mpr hp.ne_zero)) (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hs₁₂ : s₁ * s₂ ≠ 0 := mul_ne_zero hs₁ hs₂
  have hν : y₁ - l * s₁ ^ 2 ≠ 0 := by
    intro h0
    rw [h0] at hid
    have : s₁ ^ 2 * s₂ ^ 2 * x₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs₁) (pow_ne_zero 2 hs₂)) hx₃
    exact this (by rw [hid]; ring)
  obtain ⟨s₃, hs₃e⟩ : ∃ s₃ : ℚ, s₃ = (y₁ - l * s₁ ^ 2) / (s₁ * s₂) := ⟨_, rfl⟩
  have hs₃ : s₃ ≠ 0 := by rw [hs₃e]; exact div_ne_zero hν hs₁₂
  have hprod : s₁ * s₂ * s₃ = y₁ - l * s₁ ^ 2 := by
    rw [hs₃e]
    field_simp
  have hsq : x₃ = s₃ ^ 2 := by
    rw [hs₃e, div_pow, eq_div_iff (pow_ne_zero 2 hs₁₂)]
    linear_combination hid
  have h₃ : OnCurve (-(2 * p * q : ℚ)) (s₃ ^ 2) y₃ := by
    rw [← hsq]
    exact equation_iff.mp hns₃.1
  have hy₁' : y₁ = l * s₁ ^ 2 + s₁ * s₂ * s₃ := by rw [hprod]; ring
  have hy₂' : y₂ = l * s₂ ^ 2 + s₁ * s₂ * s₃ := by rw [hprod]; linear_combination hl
  have hy₃' : y₃ = l * s₃ ^ 2 + s₁ * s₂ * s₃ := by rw [hprod, ← hsq, hy₃]; ring
  have hl' : l ^ 2 = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 := by rw [← hsq, hx₃']; ring
  have hc₃ := secant_class hD hs₁ hs₂ hs₃ h₁ h₂ h₃ hy₁' hy₂' hy₃' hl'
  have hcomb := class_combine c₁ c₂
  rw [← hc₃] at hcomb
  exact mem_two_of_class hp hq hns₃ hs₃ hsq hcomb

private lemma ker_point {B x y : ℚ} (hB : B ≠ 0) (hBn : ¬IsSquare B)
    (hy : (Curve B).toAffine.Nonsingular x y)
    (hk : Affine.Point.some x y hy ∈ (descentMap hB).ker) : x ≠ 0 ∧ IsSquare x := by
  change pointClass (.some x y hy) = 1 at hk
  by_cases hx : x = 0
  · subst x
    exact (hBn ((squareClass_eq_one hB).mp hk)).elim
  · exact ⟨hx, (squareClass_eq_one hx).mp (by simpa [pointClass, hx] using hk)⟩

-- Equal companion labels give the same coset modulo doubles, including for a vertical line.
private lemma sum_mem_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hB : (-(2 * p * q : ℚ)) ≠ 0) (hBn : ¬IsSquare (-(2 * p * q : ℚ)))
    {s₁ s₂ y₁ y₂ : ℚ}
    {hy₁ : (Curve (-(2 * p * q : ℚ))).toAffine.Nonsingular (s₁ ^ 2) y₁}
    {hy₂ : (Curve (-(2 * p * q : ℚ))).toAffine.Nonsingular (s₂ ^ 2) y₂}
    (h₁ : Affine.Point.some _ _ hy₁ ∈ (descentMap hB).ker)
    (h₂ : Affine.Point.some _ _ hy₂ ∈ (descentMap hB).ker)
    {a : SquareClasses} (c₁ : squareClass (xd s₁ y₁) = a ∨
      squareClass (xd s₁ y₁) = a * squareClass (2 * p * q : ℚ))
    (c₂ : squareClass (xd s₂ y₂) = a ∨
      squareClass (xd s₂ y₂) = a * squareClass (2 * p * q : ℚ)) :
    Affine.Point.some _ _ hy₁ + Affine.Point.some _ _ hy₂ ∈ (nsmulAddMonoidHom 2).range := by
  let W := (Curve (-(2 * p * q : ℚ))).toAffine
  have hs₁ : s₁ ≠ 0 := fun h0 ↦ (ker_point hB hBn hy₁ h₁).1 (by simp [h0])
  have hs₂ : s₂ ≠ 0 := fun h0 ↦ (ker_point hB hBn hy₂ h₂).1 (by simp [h0])
  by_cases hx : s₁ ^ 2 = s₂ ^ 2
  · rcases (Affine.Point.X_eq_iff (h₁ := hy₁) (h₂ := hy₂)).mp hx with he | he
    · rw [he]
      exact ⟨Affine.Point.some _ _ hy₂, by simp [two_nsmul]⟩
    · rw [he, neg_add_cancel]
      exact zero_mem _
  have hxy : ¬(s₁ ^ 2 = s₂ ^ 2 ∧ y₁ = W.negY (s₂ ^ 2) y₂) := fun hh ↦ hx hh.1
  have hns₃ := Affine.nonsingular_negAdd hy₁ hy₂ hxy
  have hP₃ : Affine.Point.some _ _ hns₃ ∈ (descentMap hB).ker := by
    have hsum := add_mem h₁ h₂
    rw [Affine.Point.add_of_X_ne' hx] at hsum
    exact neg_mem_iff.mp hsum
  obtain ⟨hx₃, -⟩ := ker_point hB hBn hns₃ hP₃
  rw [Affine.Point.add_of_X_ne' hx]
  refine neg_mem ?_
  let l := W.slope (s₁ ^ 2) (s₂ ^ 2) y₁ y₂
  let x₃ := W.addX (s₁ ^ 2) (s₂ ^ 2) l
  have hl : l * (s₁ ^ 2 - s₂ ^ 2) = y₁ - y₂ := by
    change W.slope (s₁ ^ 2) (s₂ ^ 2) y₁ y₂ * (s₁ ^ 2 - s₂ ^ 2) = y₁ - y₂
    rw [Affine.slope_of_X_ne hx]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  have hx₃' : x₃ = l ^ 2 - s₁ ^ 2 - s₂ ^ 2 := by simp [x₃, W, Affine.addX]
  have hid : s₁ ^ 2 * s₂ ^ 2 * x₃ = (y₁ - l * s₁ ^ 2) ^ 2 := by
    have hh := congrArg (fun f : Polynomial ℚ ↦ f.eval 0)
      (Affine.addPolynomial_slope hy₁.1 hy₂.1 hxy)
    change (W.addPolynomial (s₁ ^ 2) y₁ l).eval 0 =
      (-((Polynomial.X - Polynomial.C (s₁ ^ 2)) * (Polynomial.X - Polynomial.C (s₂ ^ 2)) *
        (Polynomial.X - Polynomial.C x₃))).eval 0 at hh
    rw [Affine.addPolynomial_eq] at hh
    simp [Cubic.toPoly, W] at hh
    linear_combination -hh
  exact secant_mem hp hq hs₁ hs₂ hx₃ (equation_iff.mp hy₁.1) (equation_iff.mp hy₂.1) hns₃ hl
    hx₃' rfl hid c₁ c₂

-- Choose one companion label for each coset in ker(α)/2E. No canonical choice of a square
-- root is needed: the secant argument suffices to prove that the chosen labels are distinct.
private lemma relIndex_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hB : (-(2 * p * q : ℚ)) ≠ 0) (hBn : ¬IsSquare (-(2 * p * q : ℚ))) :
    let D := (nsmulAddMonoidHom (α := (Curve (-(2 * p * q : ℚ))).toAffine.Point) 2).range
    let K := (descentMap hB).ker
    Finite (K ⧸ D.addSubgroupOf K) ∧ D.relIndex K ≤ (dualReps p q).length := by
  classical
  let W := (Curve (-(2 * p * q : ℚ))).toAffine
  let D := (nsmulAddMonoidHom (α := W.Point) 2).range
  let K := (descentMap hB).ker
  let Q := K ⧸ D.addSubgroupOf K
  let L := (dualReps p q).toFinset
  let label (P : W.Point) (d : ℤ) : Prop :=
    (P ∈ D ∧ d = 1) ∨ (d ≠ 1 ∧ ∃ (s y : ℚ) (hy : W.Nonsingular (s ^ 2) y),
      P = .some _ _ hy ∧ (squareClass (xd s y) = squareClass (d : ℚ) ∨
        squareClass (xd s y) = squareClass (d : ℚ) * squareClass (2 * p * q : ℚ)))
  have exists_label (P : W.Point) (hP : P ∈ K) : ∃ d : L, label P d := by
    by_cases hn : P ∈ D
    · exact ⟨⟨1, by simp [L, dualReps]⟩, .inl ⟨hn, rfl⟩⟩
    obtain _ | ⟨x, y, hy⟩ := P
    · exact (hn (zero_mem _)).elim
    obtain ⟨hx, s, hs⟩ := ker_point hB hBn hy hP
    rw [← sq] at hs
    subst x
    have hs0 : s ≠ 0 := fun h ↦ hx (by simp [h])
    obtain ⟨d, hd, hc⟩ := class_xd hp hq hp2 hq2 hs0 (equation_iff.mp hy.1)
    refine ⟨⟨d, List.mem_toFinset.mpr hd⟩, .inr ⟨?_, s, y, hy, rfl, hc⟩⟩
    intro hd1
    change d = 1 at hd1
    have h1 := (squareClass_eq_one (one_ne_zero : (1 : ℚ) ≠ 0)).mpr (by simp)
    exact hn (mem_two_of_class hp hq hy hs0 rfl (by simpa [hd1, h1] using hc))
  have cover (z : Q) : ∃ d : L, ∃ k : K, (QuotientAddGroup.mk k : Q) = z ∧ label k d := by
    obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨d, hd⟩ := exists_label k k.2
    exact ⟨d, k, rfl, hd⟩
  choose f hf using cover
  have inj : Function.Injective f := by
    intro z w he
    obtain ⟨k, hk, h₁⟩ := hf z
    obtain ⟨l, hl, h₂⟩ := hf w
    rw [he] at h₁
    rw [← hk, ← hl]
    refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr ?_)
    rw [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    have hsum : (k : W.Point) + l ∈ D := by
      have hk' := k.2
      have hl' := l.2
      rcases h₁ with ⟨hkD, hk1⟩ | ⟨hk1, s, y, hy, he₁, hc₁⟩ <;>
        rcases h₂ with ⟨hlD, hl1⟩ | ⟨hl1, t, v, hv, he₂, hc₂⟩
      · exact add_mem hkD hlD
      · exact (hl1 hk1).elim
      · exact (hk1 hl1).elim
      · rw [he₁] at hk' ⊢
        rw [he₂] at hl' ⊢
        exact sum_mem_two hp hq hB hBn hk' hl' hc₁ hc₂
    have hdouble : 2 • (k : W.Point) ∈ D := ⟨k, rfl⟩
    rw [show -(k : W.Point) + l = k.val + l.val - 2 • k.val by abel]
    exact sub_mem hsum hdouble
  refine ⟨Finite.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact List.toFinset_card_le _

-- The companion coordinate of a double is a square up to the factor `2pq`.
private lemma class_of_double {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {X Y : ℚ}
    (hXY : (Curve (-(2 * p * q : ℚ))).toAffine.Nonsingular X Y) {s : ℚ} (hs : s ≠ 0)
    (hX : X = s ^ 2) (hm : Affine.Point.some X Y hXY ∈ (nsmulAddMonoidHom 2).range) :
    squareClass (xd s Y) = 1 ∨ squareClass (xd s Y) = squareClass (2 * p * q : ℚ) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hDpos : (0 : ℚ) < 2 * p * q := by positivity
  have hD := hDpos.ne'
  obtain ⟨R, hR⟩ := hm
  change 2 • R = _ at hR
  by_cases hR0 : R = 0
  · rw [hR0] at hR
    exact absurd (hR.symm.trans (nsmul_zero 2)) (Affine.Point.some_ne_zero _)
  obtain _ | ⟨x, y, hxy⟩ := R
  · exact absurd rfl hR0
  have hc := equation_iff.mp hxy.1
  change y ^ 2 = x * (x ^ 2 + -(2 * p * q : ℚ)) at hc
  by_cases hy : y = 0
  · rw [two_nsmul, Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, hy])] at hR
    exact absurd hR.symm (Affine.Point.some_ne_zero _)
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp (by rw [hc]; ring))
  have hd := xRep_double hxy hy
  rw [← two_nsmul, hR, Affine.Point.xRep_some] at hd
  have hXv : X = (x ^ 2 - -(2 * p * q : ℚ)) ^ 2 / (4 * y ^ 2) := congrFun hd 0
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℚ, s₀ * (2 * y) = x ^ 2 + 2 * p * q :=
    ⟨(x ^ 2 + 2 * p * q) / (2 * y), div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy)⟩
  have hs₀0 : s₀ ≠ 0 := by
    rintro rfl
    have : (0 : ℚ) < x ^ 2 + 2 * p * q := by positivity
    linarith
  have hXs : X = s₀ ^ 2 := by
    rw [hXv, div_eq_iff (mul_ne_zero four_ne_zero (pow_ne_zero 2 hy))]
    linear_combination (-(x ^ 2 + 2 * p * q + s₀ * (2 * y))) * hs₀
  have hY₀ : OnCurve (-(2 * p * q : ℚ)) (s₀ ^ 2) Y := by
    rw [← hXs]
    exact equation_iff.mp hXY.1
  obtain ⟨a, ha⟩ : ∃ a : ℚ, a * x = y := ⟨y / x, div_mul_cancel₀ y hx⟩
  have ha0 : a ^ 2 ≠ 0 := pow_ne_zero 2 (fun h0 ↦ hy (by rw [← ha, h0, zero_mul]))
  have hE : (a ^ 2 / 2 - s₀ ^ 2) ^ 2 = s₀ ^ 4 - 2 * p * q := by
    have h4 : 4 * x ^ 4 * ((a ^ 2 / 2 - s₀ ^ 2) ^ 2 - (s₀ ^ 4 - 2 * p * q)) = 0 := by
      linear_combination (y ^ 2 + x * (x ^ 2 - 2 * p * q)) * hc +
        (x * a + y) * (x ^ 2 * a ^ 2 + y ^ 2 - 4 * x ^ 2 * s₀ ^ 2) * ha -
        x ^ 2 * (2 * y * s₀ + x ^ 2 + 2 * p * q) * hs₀
    have h5 := (mul_eq_zero.mp h4).resolve_left (mul_ne_zero four_ne_zero (pow_ne_zero 4 hx))
    linear_combination h5
  have hsq : IsSquare (a ^ 2) := ⟨a, sq a⟩
  have base : squareClass (xd s₀ Y) = 1 ∨ squareClass (xd (-s₀) Y) = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((xd_aux hs₀0 hY₀).trans hE.symm) with hu | hu
    · left
      have : xd s₀ Y = a ^ 2 := by
        unfold xd
        rw [hu]
        ring
      rw [this]
      exact (squareClass_eq_one ha0).mpr hsq
    · right
      have : xd (-s₀) Y = a ^ 2 := by
        unfold xd
        rw [div_neg, hu]
        ring
      rw [this]
      exact (squareClass_eq_one ha0).mpr hsq
  have hpm := class_pm hD hs₀0 hY₀ base
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hX.symm.trans hXs) with rfl | rfl
  · exact hpm.1
  · exact hpm.2

/-! ### Torsion and the index of `2E(ℚ)` -/

private lemma two_torsion {B : ℚ} (hB : B ≠ 0) (hBs : ¬IsSquare (-B))
    (u : (Curve B).toAffine.Point) (hu : 2 • u = 0) : u = 0 ∨ u = torsionPoint hB := by
  obtain _ | ⟨x, y, hxy⟩ := u
  · exact .inl rfl
  right
  by_cases hy : y = 0
  · subst hy
    have hc := equation_iff.mp hxy.1
    change (0 : ℚ) ^ 2 = x * (x ^ 2 + B) at hc
    rcases mul_eq_zero.mp (by linear_combination -hc : x * (x ^ 2 + B) = 0) with hx | hx
    · exact point_of_x_zero hB hxy hx
    · exact (hBs ⟨x, by linear_combination -hx⟩).elim
  · rw [two_nsmul, Affine.Point.add_self_of_Y_ne (negY_ne hy)] at hu
    exact absurd hu (Affine.Point.some_ne_zero _)

private lemma not_double_torsion {B : ℚ} (hB : B < 0) (u : (Curve B).toAffine.Point) :
    2 • u ≠ torsionPoint hB.ne := by
  intro hu
  by_cases hu0 : u = 0
  · rw [hu0] at hu
    exact Affine.Point.some_ne_zero _ (hu.symm.trans (nsmul_zero 2))
  obtain _ | ⟨x, y, hxy⟩ := u
  · exact absurd rfl hu0
  by_cases hy : y = 0
  · rw [two_nsmul, Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, hy])] at hu
    exact Affine.Point.some_ne_zero _ hu.symm
  have hd := xRep_double hxy hy
  rw [← two_nsmul, hu] at hd
  have h0 : (0 : ℚ) = (x ^ 2 - B) ^ 2 / (4 * y ^ 2) := congrFun hd 0
  rw [eq_div_iff (mul_ne_zero four_ne_zero (pow_ne_zero 2 hy)), zero_mul] at h0
  have hpos : 0 < x ^ 2 - B := by linarith [sq_nonneg x]
  have := pow_pos hpos 2
  linarith

private lemma torsion_cases {G : Type*} [AddCommGroup G] {T : G}
    (h2 : ∀ u : G, 2 • u = 0 → u = 0 ∨ u = T) (h4 : ∀ u : G, 2 • u ≠ T) {s : G}
    (hs : s ∈ Submodule.torsion ℤ G) :
    s ∈ (nsmulAddMonoidHom (α := G) 2).range ∨
      s - T ∈ (nsmulAddMonoidHom (α := G) 2).range := by
  have hpow : ∀ k : ℕ, ∀ u : G, 2 ^ k • u = 0 → u = 0 ∨ u = T := by
    intro k
    induction k with
    | zero => exact fun u hu ↦ .inl (by simpa using hu)
    | succ k ih =>
      intro u hu
      rcases ih (2 • u) (by rw [← mul_smul, ← pow_succ]; exact hu) with h | h
      · exact h2 u h
      · exact (h4 u h).elim
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff s).mp hs
  have hz : (a : ℤ) • s = 0 := ha
  have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  have hn : (a : ℤ).natAbs • s = 0 := by
    rcases Int.natAbs_eq (a : ℤ) with h | h
    · rw [h, natCast_zsmul] at hz
      exact hz
    · rw [h, neg_smul, neg_eq_zero, natCast_zsmul] at hz
      exact hz
  obtain ⟨k, m, ⟨j, rfl⟩, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr ha0)
  rw [hkm, mul_smul] at hn
  rcases hpow k _ hn with h | h
  · refine .inl ⟨-(j • s), ?_⟩
    change 2 • -(j • s) = s
    rw [smul_neg, ← mul_smul]
    rw [add_smul, one_smul] at h
    exact neg_eq_of_add_eq_zero_right h
  · refine .inr ⟨-(j • s), ?_⟩
    change 2 • -(j • s) = s - T
    rw [smul_neg, ← mul_smul, ← h, add_smul, one_smul]
    abel

-- With `2`-primary torsion `{0, T}`, the index of `2G` is `2 ^ (rank + 1)`.
private lemma card_quot {G : Type*} [AddCommGroup G] [Module.Finite ℤ G] {T : G}
    (hT : 2 • T = 0) (hT' : T ∉ (nsmulAddMonoidHom (α := G) 2).range)
    (h2 : ∀ u : G, 2 • u = 0 → u = 0 ∨ u = T) (h4 : ∀ u : G, 2 • u ≠ T)
    [Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range)] :
    Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) = 2 * 2 ^ Module.finrank ℤ G := by
  classical
  let S := Submodule.torsion ℤ G
  let r := Module.finrank ℤ G
  let e : (G ⧸ S) ≃ₗ[ℤ] (Fin r → ℤ) :=
    (Module.finBasisOfFinrankEq ℤ (G ⧸ S)
      (finrank_quotient_eq_of_le_torsion le_rfl)).equivFun
  let cast : (Fin r → ℤ) →+ (Fin r → ZMod 2) :=
    AddMonoidHom.pi fun i ↦ (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom _ i)
  let f := cast.comp (e.toAddEquiv.toAddMonoidHom.comp S.mkQ.toAddMonoidHom)
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨x, hx⟩ := S.mkQ_surjective (e.symm fun i ↦ (a i).val)
    refine ⟨x, funext fun i ↦ ?_⟩
    change ((e (S.mkQ x) i : ℤ) : ZMod 2) = a i
    rw [hx, e.apply_symm_apply]
    simp
  let D := (nsmulAddMonoidHom (α := G) 2).range
  have hD : D ≤ f.ker := by
    intro y hy
    obtain ⟨x, hx⟩ := AddMonoidHom.mem_range.mp hy
    change 2 • x = y at hx
    change f y = 0
    rw [← hx, map_nsmul]
    ext i
    change (2 : ℕ) • f x i = 0
    rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]
  let F : G ⧸ D →+ (Fin r → ZMod 2) := QuotientAddGroup.lift D f hD
  have hF : Function.Surjective F := by
    intro a
    obtain ⟨x, rfl⟩ := hf a
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  have hT0 : S.mkQ T = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨⟨2, by norm_num⟩, ?_⟩
    change (2 : ℤ) • T = 0
    exact_mod_cast hT
  have hTk : (QuotientAddGroup.mk T : G ⧸ D) ∈ F.ker := by
    change f T = 0
    simp [f, hT0]
  have hne : (⟨QuotientAddGroup.mk T, hTk⟩ : F.ker) ≠ 0 := by
    intro he
    apply hT'
    exact (QuotientAddGroup.eq_zero_iff T).mp (congrArg Subtype.val he)
  have ht : 2 ≤ Nat.card F.ker := by
    have : Nontrivial F.ker := ⟨⟨_, 0, hne⟩⟩
    exact Finite.one_lt_card
  have key : ∀ z : F.ker, z = 0 ∨ z = ⟨_, hTk⟩ := by
    rintro ⟨z, hz⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective z
    change f g = 0 at hz
    have hdvd : ∀ i, (2 : ℤ) ∣ e (S.mkQ g) i := by
      intro i
      have hi := congrFun hz i
      change ((e (S.mkQ g) i : ℤ) : ZMod 2) = 0 at hi
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi
    let c : Fin r → ℤ := fun i ↦ e (S.mkQ g) i / 2
    have hc : e (S.mkQ g) = 2 • c := funext fun i ↦ by
      simp only [Pi.smul_apply, c]
      exact (Int.mul_ediv_cancel' (hdvd i)).symm
    obtain ⟨h, hh⟩ := S.mkQ_surjective (e.symm c)
    have hS : g - 2 • h ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_nsmul S.mkQ, hh,
        ← map_nsmul e.symm, ← hc, e.symm_apply_apply, sub_self]
    have h2h : 2 • h ∈ D := ⟨h, rfl⟩
    rcases torsion_cases h2 h4 hS with h1 | h1
    · left
      apply Subtype.ext
      change (QuotientAddGroup.mk g : G ⧸ D) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      have : g = (g - 2 • h) + 2 • h := by abel
      rw [this]
      exact add_mem h1 h2h
    · right
      apply Subtype.ext
      change (QuotientAddGroup.mk g : G ⧸ D) = QuotientAddGroup.mk T
      rw [QuotientAddGroup.eq]
      have : -g + T = -((g - 2 • h - T) + 2 • h) := by abel
      rw [this]
      exact neg_mem (add_mem h1 h2h)
  have hle : Nat.card F.ker ≤ 2 := by
    let g : Bool → F.ker := fun b ↦ if b then ⟨_, hTk⟩ else 0
    have hg : Function.Surjective g := by
      intro z
      rcases key z with hz | hz
      · exact ⟨false, by simp [g, hz]⟩
      · exact ⟨true, by simp [g, hz]⟩
    simpa using Nat.card_le_card_of_surjective g hg
  have hmul := AddSubgroup.card_ker_mul_card_range F
  rw [AddMonoidHom.range_eq_top_of_surjective _ hF, AddSubgroup.card_top] at hmul
  have hpow : Nat.card (Fin r → ZMod 2) = 2 ^ r := by simp
  rw [hpow] at hmul
  rw [← hmul, show Nat.card F.ker = 2 by omega]

private lemma not_isSquare_prime_mul {l : ℕ} (hl : l.Prime) {n : ℕ} (hn : ¬l ∣ n) :
    ¬IsSquare ((l : ℚ) * n) := by
  let : Fact l.Prime := ⟨hl⟩
  rintro ⟨w, hw⟩
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h ↦ hn (h ▸ dvd_zero _))
  have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hl0 hn0 (by rw [hw, mul_zero])
  have hv := congrArg (padicValRat l) hw
  rw [padicValRat.mul hl0 hn0, padicValRat.mul hw0 hw0, padicValRat.self hl.one_lt,
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hn] at hv
  omega

private lemma not_isSquare_mul_sq {a s : ℚ} (hs : s ≠ 0) (h : ¬IsSquare a) :
    ¬IsSquare (a * s ^ 2) := by
  rintro ⟨r, hr⟩
  apply h
  refine ⟨r / s, ?_⟩
  field_simp
  linear_combination hr

private lemma squareClass_ne {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬IsSquare (a * b)) :
    squareClass a ≠ squareClass b := by
  intro he
  apply h
  rw [← squareClass_eq_one (mul_ne_zero ha hb), squareClass_mul ha hb, he,
    squareClasses_mul_self]

private lemma not_isSquare_of_neg {a : ℚ} (ha : a < 0) : ¬IsSquare a :=
  fun hs ↦ ha.not_ge hs.nonneg

-- The two indices in the descent multiply to twice the size of the free part modulo two.
private lemma rank_formula {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hBneg : (-(2 * p * q : ℚ)) < 0)
    [Finite (descentMap hBneg.ne).range]
    [Finite ((descentMap hBneg.ne).ker ⧸ (nsmulAddMonoidHom 2).range.addSubgroupOf
      (descentMap hBneg.ne).ker)] :
    (nsmulAddMonoidHom 2).range.relIndex (descentMap hBneg.ne).ker *
      Nat.card (descentMap hBneg.ne).range =
      2 * 2 ^ Module.finrank ℤ (Curve (-(2 * p * q : ℚ))).toAffine.Point := by
  classical
  have hB : (-(2 * p * q : ℚ)) ≠ 0 := hBneg.ne
  have hBn : ¬IsSquare (-(2 * p * q : ℚ)) := not_isSquare_of_neg hBneg
  have hDn : ¬IsSquare (2 * p * q : ℚ) := by
    have := not_isSquare_prime_mul hp (n := 2 * q) (fun hd ↦ (hp.dvd_mul.mp hd).elim
      (fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2))
      (fun h3 ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h3)))
    rw [show (p : ℚ) * ((2 * q : ℕ) : ℚ) = 2 * p * q by push_cast; ring] at this
    exact this
  let W := (Curve (-(2 * p * q : ℚ))).toAffine
  let T : W.Point := torsionPoint hB
  have hDK : (nsmulAddMonoidHom (α := W.Point) 2).range ≤ (descentMap hB).ker := by
    rintro P ⟨Q, rfl⟩
    change descentMap hB (2 • Q) = 0
    rw [two_nsmul, map_add]
    exact squareClasses_mul_self (pointClass Q)
  have hKidx : (descentMap hB).ker.index = Nat.card (descentMap hB).range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (descentMap hB)).toEquiv
  have hidx := AddSubgroup.relIndex_mul_index hDK
  rw [hKidx] at hidx
  have hrel : 0 < (nsmulAddMonoidHom (α := W.Point) 2).range.relIndex (descentMap hB).ker :=
    Nat.card_pos
  have hcard : 0 < Nat.card (descentMap hB).range := Nat.card_pos
  have hidx0 : (nsmulAddMonoidHom (α := W.Point) 2).range.index ≠ 0 := by
    rw [← hidx]
    positivity
  have : Finite (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) :=
    Nat.finite_of_card_ne_zero hidx0
  let : Module.Finite ℤ W.Point := finite_of_finite_mod_two hB
  have hT : 2 • T = 0 := by rw [two_nsmul]; exact torsion_add_self hB
  have hT' : T ∉ (nsmulAddMonoidHom (α := W.Point) 2).range := by
    intro hh
    have hk := hDK hh
    change pointClass (torsionPoint hB) = 1 at hk
    exact hBn ((squareClass_eq_one hB).mp (pointClass_torsion hB ▸ hk))
  have hcq := card_quot (G := W.Point) hT hT'
    (two_torsion hB (by simpa using hDn)) (not_double_torsion hBneg)
  change (nsmulAddMonoidHom (α := W.Point) 2).range.index = _ at hcq
  rw [← hidx] at hcq
  exact hcq

private lemma rank_le_five {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    Module.finrank ℤ (Curve (-(2 * p * q : ℚ))).toAffine.Point ≤ 5 := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hBneg : (-(2 * p * q : ℚ)) < 0 := by apply neg_neg_of_pos; positivity
  obtain ⟨hfin, hcard⟩ := descentMap_bound hp hq hp2 hq2 hBneg.ne
  obtain ⟨hfin', hrel⟩ := relIndex_bound hp hq hp2 hq2 hBneg.ne (not_isSquare_of_neg hBneg)
  have h₁ : (originalReps p q).length ≤ 8 := List.length_filter_le _ _
  have h₂ : (dualReps p q).length ≤ 4 := List.length_filter_le _ _
  have h := Nat.mul_le_mul (hrel.trans h₂) (hcard.trans (Nat.mul_le_mul_left 2 h₁))
  rw [rank_formula hp hq hpq hp2 hBneg] at h
  by_contra! hlt
  have : 2 ^ 6 ≤ 2 ^ Module.finrank ℤ (Curve (-(2 * p * q : ℚ))).toAffine.Point :=
    Nat.pow_le_pow_right (by decide) hlt
  omega

-- Rank bounds `2 ≤ r ≤ 3` from the index of `2E(ℚ)`.
private lemma main_bounds {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hp8 : p % 8 = 1)
    (hqp : q = 2 * p + 9) (hm : m ^ 2 = p + 8 * q) :
    2 ≤ Module.finrank ℤ (Curve (-(2 * p * q : ℚ))).toAffine.Point ∧
      Module.finrank ℤ (Curve (-(2 * p * q : ℚ))).toAffine.Point ≤ 3 := by
  classical
  have hq8 : q % 8 = 3 := by omega
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  obtain ⟨horig, hdual⟩ := rep_lengths hp8 hq8
  have hpq : p ≠ q := by omega
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hDpos : (0 : ℚ) < 2 * p * q := by positivity
  have hBneg : (-(2 * p * q : ℚ)) < 0 := neg_neg_of_pos hDpos
  have hB : (-(2 * p * q : ℚ)) ≠ 0 := hBneg.ne
  have hBn : ¬IsSquare (-(2 * p * q : ℚ)) := not_isSquare_of_neg hBneg
  have hpn : ¬IsSquare (p : ℚ) := by
    simpa using not_isSquare_prime_mul hp (n := 1) hp.not_dvd_one
  have hqn : ¬IsSquare (q : ℚ) := by
    simpa using not_isSquare_prime_mul hq (n := 1) hq.not_dvd_one
  have h2qn : ¬IsSquare (q * 2 : ℚ) := by
    have := not_isSquare_prime_mul hq (n := 2)
      (fun h2 ↦ hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
    simpa using this
  have hqpQ : (q : ℚ) = 2 * p + 9 := by exact_mod_cast hqp
  have hmQ : (m : ℚ) ^ 2 = p + 8 * q := by exact_mod_cast hm
  let W := (Curve (-(2 * p * q : ℚ))).toAffine
  change 2 ≤ Module.finrank ℤ W.Point ∧ Module.finrank ℤ W.Point ≤ 3
  let T : W.Point := torsionPoint hB
  obtain ⟨hfin, hcard'⟩ := descentMap_bound hp hq hp2 hq2 hB
  have hcard := hcard'.trans (Nat.mul_le_mul_left 2 horig)
  obtain ⟨hfin', hrel'⟩ := relIndex_bound hp hq hp2 hq2 hB hBn
  have hrel_le := hrel'.trans hdual
  -- A point of the kernel of `α` outside `2E(ℚ)`.
  have hm0 : (m : ℚ) ≠ 0 := by
    intro h0
    rw [h0] at hmQ
    have : (0 : ℚ) < p + 8 * q := by positivity
    linarith
  obtain ⟨s₀, hs₀e⟩ : ∃ s₀ : ℚ, s₀ = m / 2 := ⟨_, rfl⟩
  have hs₀ : s₀ ≠ 0 := by rw [hs₀e]; exact div_ne_zero hm0 two_ne_zero
  have hs₀sq : 4 * s₀ ^ 2 = p + 8 * q := by rw [hs₀e, ← hmQ]; ring
  have hQc : OnCurve (-(2 * p * q : ℚ)) (s₀ ^ 2) (s₀ * (p - 8 * q) / 4) := by
    unfold OnCurve
    linear_combination (-s₀ ^ 2 * ((p + 8 * q) / 4 + s₀ ^ 2) / 4) * hs₀sq
  let Qp : W.Point := .some _ _ (nonsingular_of_onCurve hB hQc)
  have hxdQ : xd s₀ (s₀ * (p - 8 * q) / 4) = p := by
    have : s₀ * (p - 8 * q) / 4 / s₀ = (p - 8 * q) / 4 := by field_simp
    unfold xd
    rw [this]
    linear_combination hs₀sq / 2
  have hQK : Qp ∈ (descentMap hB).ker := by
    change pointClass Qp = 1
    change (if s₀ ^ 2 = 0 then _ else squareClass (s₀ ^ 2)) = 1
    rw [ite_eq_right (pow_ne_zero 2 hs₀)]
    exact (squareClass_eq_one (pow_ne_zero 2 hs₀)).mpr ⟨s₀, sq s₀⟩
  have hp0' : (p : ℚ) ≠ 0 := hp0.ne'
  have hpD : squareClass (p : ℚ) ≠ squareClass (2 * p * q : ℚ) := by
    refine squareClass_ne hp0' hDpos.ne' ?_
    rw [show (p : ℚ) * (2 * p * q) = q * 2 * p ^ 2 by ring]
    exact not_isSquare_mul_sq hp0' h2qn
  have hQn : Qp ∉ (nsmulAddMonoidHom 2).range := by
    intro hh
    have := class_of_double hp hq _ hs₀ rfl hh
    rw [hxdQ] at this
    rcases this with h1 | h1
    · exact hpn ((squareClass_eq_one hp0').mp h1)
    · exact hpD h1
  have hrel_ge : 2 ≤ (nsmulAddMonoidHom (α := W.Point) 2).range.relIndex (descentMap hB).ker := by
    have hne : (QuotientAddGroup.mk ⟨Qp, hQK⟩ : (descentMap hB).ker ⧸
        (nsmulAddMonoidHom (α := W.Point) 2).range.addSubgroupOf (descentMap hB).ker) ≠ 0 := by
      intro h0
      exact hQn (AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff _).mp h0))
    have : Nontrivial ((descentMap hB).ker ⧸
        (nsmulAddMonoidHom (α := W.Point) 2).range.addSubgroupOf (descentMap hB).ker) :=
      ⟨⟨_, 0, hne⟩⟩
    change 1 < Nat.card ((descentMap hB).ker ⧸
      (nsmulAddMonoidHom (α := W.Point) 2).range.addSubgroupOf (descentMap hB).ker)
    exact Finite.one_lt_card
  -- Four points with distinct square classes.
  have hq0' : (q : ℚ) ≠ 0 := hq0.ne'
  have h2p : (-(2 * p) : ℚ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hP₁ : OnCurve (-(2 * p * q : ℚ)) q (3 * q) := by
    unfold OnCurve
    linear_combination (-(q : ℚ) ^ 2) * hqpQ
  have hP₂ : OnCurve (-(2 * p * q : ℚ)) (-(2 * p)) (6 * p) := by
    unfold OnCurve
    linear_combination (-4 * (p : ℚ) ^ 2) * hqpQ
  let u : Fin 4 → W.Point := ![0, T, .some _ _ (nonsingular_of_onCurve hB hP₁),
    .some _ _ (nonsingular_of_onCurve hB hP₂)]
  let w : Fin 4 → SquareClasses := ![1, squareClass (-(2 * p * q : ℚ)), squareClass (q : ℚ),
    squareClass (-(2 * p) : ℚ)]
  have hαu : ∀ i, descentMap hB (u i) = Additive.ofMul (w i) := by
    intro i
    fin_cases i
    · rfl
    · exact congrArg Additive.ofMul (pointClass_torsion hB)
    · change Additive.ofMul (if (q : ℚ) = 0 then _ else squareClass (q : ℚ)) = _
      rw [ite_eq_right hq0']
      rfl
    · change Additive.ofMul (if (-(2 * p) : ℚ) = 0 then _ else squareClass (-(2 * p) : ℚ)) = _
      rw [ite_eq_right h2p]
      rfl
  have d₁ : (1 : SquareClasses) ≠ squareClass (-(2 * p * q : ℚ)) :=
    fun he ↦ hBn ((squareClass_eq_one hB).mp he.symm)
  have d₂ : (1 : SquareClasses) ≠ squareClass (q : ℚ) :=
    fun he ↦ hqn ((squareClass_eq_one hq0').mp he.symm)
  have d₃ : (1 : SquareClasses) ≠ squareClass (-(2 * p) : ℚ) :=
    fun he ↦ not_isSquare_of_neg (by linarith) ((squareClass_eq_one h2p).mp he.symm)
  have d₄ : squareClass (-(2 * p * q : ℚ)) ≠ squareClass (q : ℚ) :=
    squareClass_ne hB hq0' (not_isSquare_of_neg (by nlinarith))
  have d₅ : squareClass (-(2 * p * q : ℚ)) ≠ squareClass (-(2 * p) : ℚ) := by
    refine squareClass_ne hB h2p ?_
    rw [show (-(2 * p * q : ℚ)) * (-(2 * p)) = q * (2 * p) ^ 2 by ring]
    exact not_isSquare_mul_sq (by positivity) hqn
  have d₆ : squareClass (q : ℚ) ≠ squareClass (-(2 * p) : ℚ) :=
    squareClass_ne hq0' h2p (not_isSquare_of_neg (by nlinarith))
  have hw : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [w, d₁, d₂, d₃, d₄, d₅, d₆, d₁.symm, d₂.symm, d₃.symm, d₄.symm, d₅.symm,
        d₆.symm] at hij ⊢
  let v : Fin 4 → (descentMap hB).range := fun i ↦ ⟨descentMap hB (u i), u i, rfl⟩
  have hv : Function.Injective v := by
    intro i j hij
    apply hw
    have := congrArg Subtype.val hij
    change descentMap hB (u i) = descentMap hB (u j) at this
    rw [hαu, hαu] at this
    exact this
  have hcard4 : 4 ≤ Nat.card (descentMap hB).range := by
    simpa using Nat.card_le_card_of_injective v hv
  -- The index of `2E(ℚ)`.
  have hcq := rank_formula hp hq hpq hp2 hBneg
  have hrel : (nsmulAddMonoidHom (α := W.Point) 2).range.relIndex (descentMap hB).ker = 2 :=
    le_antisymm hrel_le hrel_ge
  rw [hrel] at hcq
  have hpw : 2 ^ Module.finrank ℤ W.Point = Nat.card (descentMap hB).range :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcq.symm
  constructor
  · by_contra hlt
    have : 2 ^ Module.finrank ℤ W.Point ≤ 2 ^ 1 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · by_contra hlt
    have : 2 ^ 4 ≤ 2 ^ Module.finrank ℤ W.Point :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

end MetaMathlibExt.finrank_point_two_mul_mul_eq_three

namespace MetaMathlibExt

@[expose] public section

/-- **Odd-rank curves y² = x³ − 2pqx: a rank three family.** Let $r \in \mathbb{N}$ be such
that $p = 272r^2 + 120r + 9$ and $q = 2p + 9 = 544r^2 + 240r + 27$ are both prime, and let $E$
be the elliptic curve $y^2 = x^3 - 2pqx$ over $\mathbb{Q}$. If the rank of the group
$E(\mathbb{Q})$ of rational points is odd, then it equals $3$.

The odd-rank hypothesis stands for the parity conjecture for $E$. No separate $r > 0$ hypothesis
is needed because $272 \cdot 0^2 + 120 \cdot 0 + 9 = 9$ is composite, so primality of $p$ already
forces $r > 0$.

Source: Renz Jimwel Mina and Jerico Bacani, *Rank of the Elliptic Curve y^2=x^3-2pqx*,
INTEGERS 26 (2026), Article A51, Theorem 2 (`integers-2026-A51-thm-2`). -/
public theorem finrank_point_two_mul_mul_eq_three {r : ℕ}
    (hp : (272 * r ^ 2 + 120 * r + 9).Prime) (hq : (544 * r ^ 2 + 240 * r + 27).Prime)
    (E : WeierstrassCurve ℚ)
    (hE : E = ⟨0, 0, 0,
      -(2 * (272 * r ^ 2 + 120 * r + 9 : ℕ) * (544 * r ^ 2 + 240 * r + 27 : ℕ) : ℚ), 0⟩)
    (hparity : Odd (Module.finrank ℤ E.toProjective.Point)) :
    Module.finrank ℤ E.toProjective.Point = 3
    := by
  subst E
  have erank := (WeierstrassCurve.Projective.Point.toAffineAddEquiv
    (TwoPQDescent.Curve (-(2 * ((272 * r ^ 2 + 120 * r + 9 : ℕ) : ℚ) *
      ((544 * r ^ 2 + 240 * r + 27 : ℕ) : ℚ)))).toProjective).toIntLinearEquiv.finrank_eq
  rw [erank] at hparity ⊢
  have h8 : ∀ a : ℕ, (8 * a + 1) % 8 = 1 := fun a ↦ by omega
  obtain ⟨hlo, hhi⟩ := finrank_point_two_mul_mul_eq_three.main_bounds (m := 68 * r + 15) hp hq
    (by rw [show 272 * r ^ 2 + 120 * r + 9 = 8 * (34 * r ^ 2 + 15 * r + 1) + 1 by ring]
        exact h8 _)
    (by ring) (by ring)
  suffices ∀ n : ℕ, 2 ≤ n → n ≤ 3 → Odd n → n = 3 from this _ hlo hhi hparity
  rintro n h2 h3 ⟨k, hk⟩
  omega

/-- **Odd-rank curves y² = x³ − 2pqx: rank one, three or five case.** Let $p \ne q$ be primes
with $p \equiv q \equiv 1 \pmod 8$ and Legendre symbol $\left(\frac{p}{q}\right) = 1$, and let
$E$ be the elliptic curve $y^2 = x^3 - 2pqx$ over $\mathbb{Q}$. If the rank of the group
$E(\mathbb{Q})$ of rational points is odd, then it equals $1$, $3$ or $5$.

The odd-rank hypothesis stands for the parity conjecture for $E$.

Source: Renz Jimwel Mina and Jerico Bacani, *Rank of the Elliptic Curve y^2=x^3-2pqx*,
INTEGERS 26 (2026), Article A51, Theorem 1 (iii) (not read; unverified)
(`integers-2026-A51-thm-1`). -/
public theorem finrank_point_two_mul_mul_eq_one_or_three_or_five {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (E : WeierstrassCurve ℚ)
    (hE : E = ⟨0, 0, 0, -(2 * p * q : ℚ), 0⟩)
    (hcase : p % 8 = 1 ∧ q % 8 = 1 ∧ jacobiSym p q = 1)
    (hparity : Odd (Module.finrank ℤ E.toProjective.Point)) :
    Module.finrank ℤ E.toProjective.Point = 1 ∨ Module.finrank ℤ E.toProjective.Point = 3 ∨
      Module.finrank ℤ E.toProjective.Point = 5 := by
  subst E
  let W := TwoPQDescent.Curve (-(2 * p * q : ℚ))
  have erank := (WeierstrassCurve.Projective.Point.toAffineAddEquiv
    W.toProjective).toIntLinearEquiv.finrank_eq
  rw [erank] at hparity ⊢
  -- The uniform bound only needs the two residue conditions to exclude the prime 2.
  obtain ⟨hp8, hq8, -⟩ := hcase
  have hle := finrank_point_two_mul_mul_eq_three.rank_le_five hp hq hpq (by omega) (by omega)
  suffices ∀ n : ℕ, n ≤ 5 → Odd n → n = 1 ∨ n = 3 ∨ n = 5 from this _ hle hparity
  rintro n hn ⟨k, hk⟩
  omega

end

end MetaMathlibExt
