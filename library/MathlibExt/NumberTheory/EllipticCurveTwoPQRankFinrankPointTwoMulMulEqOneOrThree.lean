/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.NumberTheory.EllipticCurveTwoPQRank
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank one or three for odd-rank curves `y² = x³ - 2pqx`

We prove `MetaMathlibExt.finrank_point_two_mul_mul_eq_one_or_three`: for distinct primes `p` and
`q` in the residue and Legendre-symbol cases of Mina and Bacani's Theorem 1(ii), an odd rank of
`y² = x³ - 2pqx` over `ℚ` equals one or three.

The descent map of `MathlibExt.NumberTheory.EllipticCurveTwoPQRank` sends the identity to `1`,
the point `(0, 0)` to the square class of `-2pq` and every other point to the square class of its
`x`-coordinate. In these cases its image has at most twelve elements. Its kernel consists of the
identity and the affine points whose `x`-coordinate is a nonzero rational square. Such a point
lifts to the companion curve `y² = x³ + 8pqx`, and an explicit identity for three collinear
kernel points shows that, for suitable choices of the lifts, the square classes of their
`x`-coordinates multiply to the class of `2pq`. On the companion curve only the classes of `1`,
`c`, `2pq` and `2pqc` occur, for an integer `c` fixed by the case, and a kernel point with a lift
whose `x`-coordinate has class `1` or `2pq` is a double. Hence the sum of two kernel points that
are not doubles is a double, and the doubles have index at most two in the kernel. So
`E(ℚ) / 2E(ℚ)` has at most `24` elements, and since `(0, 0)` is not a double, the rank is at most
three.
-/

namespace MetaMathlibExt.TwoPQOddRank

open WeierstrassCurve TwoPQDescent

private def OddCases (p q : ℕ) : Prop :=
  (p % 8 = 1 ∧ q % 8 = 1 ∧ jacobiSym p q = -1) ∨ (p % 8 = 7 ∧ q % 8 = 7) ∨
    (p % 8 = 1 ∧ q % 8 ∈ [3, 5, 7] ∧ jacobiSym p q = 1)

private lemma oddCases_ne_two {p q : ℕ} (h : OddCases p q) : p ≠ 2 ∧ q ≠ 2 := by
  simp only [OddCases, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

private lemma originalReps_length {p q : ℕ} (hp : p % 8 = 1) (hq : q % 8 ∈ [3, 5, 7]) :
    (originalReps p q).length ≤ 4 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq <;>
    simp only [originalReps, signedFactors, List.filter_cons, List.filter_nil,
      admissible, Int.cast_one, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
      cast_mod8 hp, cast_mod8 hq] <;> exact of_decide_eq_true rfl

private lemma odd_not_dvd {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) {b : ℤ}
    (hb : b = 2 ∨ b = -2 ∨ b = 8) : ¬(l : ℤ) ∣ b := by
  intro h
  have h8 : (l : ℤ) ∣ ((2 : ℕ) : ℤ) ^ 3 := by
    rcases hb with rfl | rfl | rfl
    · exact h.trans ⟨4, by norm_num⟩
    · exact h.trans ⟨-4, by norm_num⟩
    · exact h
  rw [← Int.natCast_pow, Int.natCast_dvd_natCast] at h8
  exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h8))

-- A quartic with a prime once in one coefficient forces a Jacobi symbol to be nonnegative.
private lemma no_quartic {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) {a b u v w : ℤ}
    (hb : b = 2 ∨ b = -2 ∨ b = 8) (hc : u.natAbs.Coprime v.natAbs)
    (hw : w ^ 2 = ((l : ℤ) * b) * u ^ 4 + a * v ^ 4) (hJ : jacobiSym a l = -1) : False :=
  ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ (quartic_square_mod hl (odd_not_dvd hl hl2 hb) hc hw)

private lemma mod_eight_ne {n a : ℕ} (hn : n % 8 = a) (ha : a ≠ 1) (ha8 : a < 8)
    (h : ((n : ℤ) : ZMod 8) = 1) : False := by
  rw [Int.cast_natCast, cast_mod8 hn] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha8, show (1 : ZMod 8).val = 1 by decide] at hv
  exact ha hv

private lemma mod_eight_mul_ne {m n a : ℕ} (hm : m % 8 = 1) (hn : n % 8 = a) (ha : a ≠ 1)
    (ha8 : a < 8) (h : (((m : ℤ) * n : ℤ) : ZMod 8) = 1) : False := by
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, cast_mod8 hm, cast_mod8 hn,
    Nat.cast_one, one_mul] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha8, show (1 : ZMod 8).val = 1 by decide] at hv
  exact ha hv

private lemma jacobi_neg_one {a : ℤ} {b : ℕ} (hb : b % 4 = 1) (h : jacobiSym a b = -1) :
    jacobiSym (-a) b = -1 := by
  rw [jacobiSym.neg a (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_one_mod_four hb, h, one_mul]

private lemma jacobi_neg_three {a : ℤ} {b : ℕ} (hb : b % 4 = 3) (h : jacobiSym a b = 1) :
    jacobiSym (-a) b = -1 := by
  rw [jacobiSym.neg a (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four hb, h, mul_one]

-- The square classes of x-coordinates on `y² = x³ - 2pqx` come from at most six divisors.
private lemma orig_list {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : OddCases p q) :
    ∃ L : List ℤ, (1 : ℤ) ∈ L ∧ L.length ≤ 6 ∧ ∀ x y : ℚ, x ≠ 0 →
      OnCurve (-(2 * p * q : ℚ)) x y → ∃ d ∈ L, ∃ s : ℚ, s ≠ 0 ∧
        (x = (d : ℚ) * s ^ 2 ∨ (-(2 * p * q : ℚ)) / x = (d : ℚ) * s ^ 2) := by
  have ⟨hp2, hq2⟩ := oddCases_ne_two h
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  rcases h with ⟨hp8, hq8, hJ⟩ | ⟨hp8, hq8⟩ | ⟨hp8, hq8, _⟩
  · have hp4 : p % 4 = 1 := by omega
    have hq4 : q % 4 = 1 := by omega
    have hJ' : jacobiSym q p = -1 := by
      rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hqodd]
      exact hJ
    refine ⟨[1, -1, (p : ℤ) * q, -((p : ℤ) * q)], by simp, by simp, ?_⟩
    intro x y hx hxy
    obtain ⟨d, e, u, v, w, s, hm, hc, hw, _, hs0, hs⟩ := original_quartic hp hq hp2 hq2 hx hxy
    refine ⟨d, ?_, s, hs0, hs⟩
    simp only [signedFactors, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · simp
    · exact (no_quartic hq hq2 (w := w) (b := -2) (.inr (.inl rfl)) hc.symm
        (by linear_combination hw) hJ).elim
    · exact (no_quartic hq hq2 (w := w) (b := 2) (.inl rfl) hc.symm
        (by linear_combination hw) (jacobi_neg_one hq4 hJ)).elim
    · exact (no_quartic hp hp2 (w := w) (b := -2) (.inr (.inl rfl)) hc.symm
        (by linear_combination hw) hJ').elim
    · exact (no_quartic hp hp2 (w := w) (b := 2) (.inl rfl) hc.symm
        (by linear_combination hw) (jacobi_neg_one hp4 hJ')).elim
    · simp
    · simp
  · have hp4 : p % 4 = 3 := by omega
    have hq4 : q % 4 = 3 := by omega
    have hrec := jacobiSym.quadratic_reciprocity_three_mod_four hq4 hp4
    have hgcd : (p : ℤ).gcd (q : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes hp hq).mpr hpq
    rcases jacobiSym.eq_one_or_neg_one hgcd with hJ | hJ
    · have hJ' : jacobiSym q p = -1 := by rw [hrec, hJ]
      refine ⟨[1, -1, (p : ℤ) * q, -((p : ℤ) * q), p, -(q : ℤ)], by simp, by simp, ?_⟩
      intro x y hx hxy
      obtain ⟨d, e, u, v, w, s, hm, hc, hw, _, hs0, hs⟩ := original_quartic hp hq hp2 hq2 hx hxy
      refine ⟨d, ?_, s, hs0, hs⟩
      simp only [signedFactors, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
      · simp
      · exact (no_quartic hq hq2 (w := w) (b := 2) (.inl rfl) hc.symm
          (by linear_combination hw) (jacobi_neg_three hq4 hJ)).elim
      · exact (no_quartic hp hp2 (w := w) (b := -2) (.inr (.inl rfl)) hc.symm
          (by linear_combination hw) hJ').elim
      · simp
      · simp
      · simp
    · have hJ' : jacobiSym q p = 1 := by rw [hrec, hJ, neg_neg]
      refine ⟨[1, -1, (p : ℤ) * q, -((p : ℤ) * q), q, -(p : ℤ)], by simp, by simp, ?_⟩
      intro x y hx hxy
      obtain ⟨d, e, u, v, w, s, hm, hc, hw, _, hs0, hs⟩ := original_quartic hp hq hp2 hq2 hx hxy
      refine ⟨d, ?_, s, hs0, hs⟩
      simp only [signedFactors, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
      · exact (no_quartic hq hq2 (w := w) (b := -2) (.inr (.inl rfl)) hc.symm
          (by linear_combination hw) hJ).elim
      · simp
      · simp
      · exact (no_quartic hp hp2 (w := w) (b := 2) (.inl rfl) hc.symm
          (by linear_combination hw) (jacobi_neg_three hp4 hJ')).elim
      · simp
      · simp
  · refine ⟨(originalReps p q).map Prod.fst, ?_, ?_, ?_⟩
    · refine List.mem_map.mpr ⟨(1, (p : ℤ) * q), ?_, rfl⟩
      simp [originalReps, signedFactors, admissible]
    · rw [List.length_map]
      exact (originalReps_length hp8 hq8).trans (by norm_num)
    · intro x y hx hxy
      obtain ⟨d, e, u, v, w, s, hm, hc, hw, hloc, hs0, hs⟩ := original_quartic hp hq hp2 hq2 hx hxy
      refine ⟨d, List.mem_map.mpr ⟨(d, e), ?_, rfl⟩, s, hs0, hs⟩
      simpa [originalReps, hloc] using hm

private lemma dual_point {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    {x y : ℚ} (hx : x ≠ 0) (hxy : OnCurve (8 * p * q) x y) :
    ∃ (d e u v w : ℤ) (s : ℚ), 0 < d ∧ (d, e) ∈ signedFactors p q ∧
      u.natAbs.Coprime v.natAbs ∧ w ^ 2 = d * u ^ 4 + 8 * e * v ^ 4 ∧ (d : ZMod 8) = 1 ∧
      s ≠ 0 ∧ (x = (d : ℚ) * s ^ 2 ∨ (8 * p * q : ℚ) / x = (d : ℚ) * s ^ 2) := by
  obtain ⟨d, e, u, v, w, s, hd, hm, hc, hw, hd8, hds⟩ := dual_quartic hp hq hp2 hq2 hx hxy
  have hB : (8 * p * q : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero))
      (by exact_mod_cast hq.ne_zero)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rcases hds with hh | hh
    · exact hx (by simpa using hh)
    · exact div_ne_zero hB hx (by simpa using hh)
  exact ⟨d, e, u, v, w, s, hd, hm, hc, hw, hd8, hs0, hds⟩

-- On `y² = x³ + 8pqx` only the square classes of `1`, `c`, `2pq` and `2pqc` occur.
private lemma dual_list {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : OddCases p q) :
    ∃ c : ℤ, ∀ x y : ℚ, x ≠ 0 → OnCurve (8 * p * q) x y → ∃ (d : ℤ) (s : ℚ),
      (d = 1 ∨ d = c) ∧ s ≠ 0 ∧ (x = (d : ℚ) * s ^ 2 ∨ (8 * p * q : ℚ) / x = (d : ℚ) * s ^ 2) := by
  have ⟨hp2, hq2⟩ := oddCases_ne_two h
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hpq0 : (0 : ℤ) ≤ (p : ℤ) * q := by positivity
  rcases h with ⟨hp8, hq8, hJ⟩ | ⟨hp8, hq8⟩ | ⟨hp8, hq8, _⟩
  · have hp4 : p % 4 = 1 := by omega
    have hJ' : jacobiSym q p = -1 := by
      rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hqodd]
      exact hJ
    refine ⟨(p : ℤ) * q, fun x y hx hxy ↦ ?_⟩
    obtain ⟨d, e, u, v, w, s, hd, hm, hc, hw, _, hs0, hs⟩ := dual_point hp hq hp2 hq2 hx hxy
    refine ⟨d, s, ?_, hs0, hs⟩
    simp only [signedFactors, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · omega
    · exact (no_quartic hq hq2 (w := w) (b := 8) (.inr (.inr rfl)) hc.symm
        (by linear_combination hw) hJ).elim
    · omega
    · exact (no_quartic hp hp2 (w := w) (b := 8) (.inr (.inr rfl)) hc.symm
        (by linear_combination hw) hJ').elim
    · omega
    · exact .inr rfl
    · omega
  · refine ⟨(p : ℤ) * q, fun x y hx hxy ↦ ?_⟩
    obtain ⟨d, e, u, v, w, s, hd, hm, _, _, hm8, hs0, hs⟩ := dual_point hp hq hp2 hq2 hx hxy
    refine ⟨d, s, ?_, hs0, hs⟩
    simp only [signedFactors, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · omega
    · exact (mod_eight_ne hp8 (by decide) (by decide) hm8).elim
    · omega
    · exact (mod_eight_ne hq8 (by decide) (by decide) hm8).elim
    · omega
    · exact .inr rfl
    · omega
  · refine ⟨p, fun x y hx hxy ↦ ?_⟩
    obtain ⟨d, e, u, v, w, s, hd, hm, _, _, hm8, hs0, hs⟩ := dual_point hp hq hp2 hq2 hx hxy
    refine ⟨d, s, ?_, hs0, hs⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq8
    simp only [signedFactors, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · omega
    · exact .inr rfl
    · omega
    · exfalso
      rcases hq8 with hq8 | hq8 | hq8 <;> exact mod_eight_ne hq8 (by decide) (by decide) hm8
    · omega
    · exfalso
      rcases hq8 with hq8 | hq8 | hq8 <;>
        exact mod_eight_mul_ne hp8 hq8 (by decide) (by decide) hm8
    · omega

/-- For a point `(s², y)` of `y² = x(x² + B)` with `s ≠ 0`, the `x`-coordinate of its lift to the
companion curve `y² = x(x² - 4B)`. The formula is total; at `s = 0` it is not a lift. -/
private noncomputable def liftX (s y : ℚ) : ℚ := 2 * (s ^ 2 + y / s)

private lemma lift_sq {B s y : ℚ} (hs : s ≠ 0) (h : OnCurve B (s ^ 2) y) :
    (y / s) ^ 2 = s ^ 4 + B := by
  unfold OnCurve at h
  field_simp
  linear_combination h

private lemma liftX_onCurve {B s y : ℚ} (hs : s ≠ 0) (h : OnCurve B (s ^ 2) y) :
    OnCurve (-4 * B) (liftX s y) (2 * s * liftX s y) := by
  have ht := lift_sq hs h
  unfold OnCurve liftX
  linear_combination (-8 * (s ^ 2 + y / s)) * ht

private lemma liftX_mul_neg {B s y : ℚ} (hs : s ≠ 0) (h : OnCurve B (s ^ 2) y) :
    liftX s y * liftX (-s) y = -4 * B := by
  have ht := lift_sq hs h
  unfold liftX
  have hn : y / -s = -(y / s) := by rw [div_neg]
  rw [hn]
  linear_combination (-4) * ht

private lemma liftX_ne_zero {B s y : ℚ} (hB : B ≠ 0) (hs : s ≠ 0) (h : OnCurve B (s ^ 2) y) :
    liftX s y ≠ 0 := by
  intro h0
  have hm := liftX_mul_neg hs h
  rw [h0, zero_mul] at hm
  exact hB (by linarith)

private lemma liftX_neg_neg (s y : ℚ) : liftX (-s) (-y) = liftX s y := by
  unfold liftX
  rw [div_neg, neg_div, neg_neg, neg_sq]

-- Lift twice through the two-isogeny formulas. The hypothesis allows the first lift to be
-- chosen with square x-coordinate.
private lemma double_of_lift {B X Y s : ℚ} (hB : B ≠ 0) (hs : s ≠ 0) (hX : X = s ^ 2)
    (hXY : OnCurve B X Y)
    (hsq : IsSquare (liftX s Y) ∨ IsSquare (-4 * B / liftX s Y)) :
    ∃ x y : ℚ, x ≠ 0 ∧ y ≠ 0 ∧ OnCurve B x y ∧ X = (x ^ 2 - B) ^ 2 / (4 * y ^ 2) := by
  subst hX
  have hD : -4 * B ≠ 0 := mul_ne_zero (by norm_num) hB
  have hQ := liftX_ne_zero hB hs hXY
  have hQD := liftX_onCurve hs hXY
  have hQX : liftX s Y + -4 * B / liftX s Y = 4 * s ^ 2 := by
    have hm := liftX_mul_neg hs hXY
    have hdiv : -4 * B / liftX s Y = liftX (-s) Y := by
      rw [div_eq_iff hQ]
      linear_combination -hm
    rw [hdiv]
    unfold liftX
    rw [div_neg, neg_sq]
    ring
  have hnorm : ∃ U V : ℚ, U ≠ 0 ∧ IsSquare U ∧ OnCurve (-4 * B) U V ∧
      U + -4 * B / U = 4 * s ^ 2 := by
    rcases hsq with hs' | hs'
    · exact ⟨_, _, hQ, hs', hQD, hQX⟩
    · refine ⟨-4 * B / liftX s Y, _, div_ne_zero hD hQ, hs', invert_x hQ hQD, ?_⟩
      have hdd : -4 * B / (-4 * B / liftX s Y) = liftX s Y := by field_simp
      rw [hdd, add_comm]
      exact hQX
  obtain ⟨U, V, hU, ⟨r, hr⟩, hUV, hUX⟩ := hnorm
  rw [← pow_two] at hr
  have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at hU
  rw [hr] at hUV
  obtain ⟨x, hx, hxy, hxU⟩ := lift_x hB hr0 hUV
  refine ⟨x, r * x, hx, mul_ne_zero hr0 hx, hxy, ?_⟩
  have hval : U = (x ^ 2 + B) / x := by
    rw [hr, ← hxU]
    field_simp
  change (r * x) ^ 2 = x * (x ^ 2 + B) at hxy
  have hsum : x ^ 2 + B ≠ 0 :=
    right_ne_zero_of_mul (hxy ▸ pow_ne_zero 2 (mul_ne_zero hr0 hx))
  have hcalc : U + -4 * B / U = (x ^ 2 - B) ^ 2 / (x * (x ^ 2 + B)) := by
    rw [hval]
    field_simp
    ring
  rw [hcalc, ← hxy] at hUX
  rw [mul_comm (4 : ℚ) ((r * x) ^ 2), ← div_div, hUX]
  ring

-- The product of the three lifts along a line is `-4B` times a square.
private lemma line_core {B l n s₁ s₂ s₃ : ℚ} (h₁ : s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 = l ^ 2)
    (h₂ : s₁ ^ 2 * s₂ ^ 2 + s₁ ^ 2 * s₃ ^ 2 + s₂ ^ 2 * s₃ ^ 2 = B - 2 * l * n)
    (hc : -(s₁ * s₂ * s₃) = n) :
    (s₁ * (s₁ ^ 3 + (l * s₁ ^ 2 + n))) * (s₂ * (s₂ ^ 3 + (l * s₂ ^ 2 + n))) *
      (s₃ * (s₃ ^ 3 + (l * s₃ ^ 2 + n))) =
      -(B / 2) * n ^ 2 * (l + s₁ + s₂ + s₃) ^ 2 := by
  have g₁ : s₁ ^ 3 + (l * s₁ ^ 2 + n) = (l + s₁ + s₂ + s₃) * s₁ ^ 2 -
      (s₁ * s₂ + s₁ * s₃ + s₂ * s₃) * s₁ := by linear_combination -hc
  have g₂ : s₂ ^ 3 + (l * s₂ ^ 2 + n) = (l + s₁ + s₂ + s₃) * s₂ ^ 2 -
      (s₁ * s₂ + s₁ * s₃ + s₂ * s₃) * s₂ := by linear_combination -hc
  have g₃ : s₃ ^ 3 + (l * s₃ ^ 2 + n) = (l + s₁ + s₂ + s₃) * s₃ ^ 2 -
      (s₁ * s₂ + s₁ * s₃ + s₂ * s₃) * s₃ := by linear_combination -hc
  have hP : ((l + s₁ + s₂ + s₃) * s₁ - (s₁ * s₂ + s₁ * s₃ + s₂ * s₃)) *
      ((l + s₁ + s₂ + s₃) * s₂ - (s₁ * s₂ + s₁ * s₃ + s₂ * s₃)) *
      ((l + s₁ + s₂ + s₃) * s₃ - (s₁ * s₂ + s₁ * s₃ + s₂ * s₃)) =
      -(B / 2) * (l + s₁ + s₂ + s₃) ^ 2 := by
    linear_combination ((s₁ * s₂ + s₁ * s₃ + s₂ * s₃) ^ 2 / 2) * h₁ -
      ((l + s₁ + s₂ + s₃) ^ 2 / 2) * h₂ - (l + s₁ + s₂ + s₃) ^ 2 * l * hc
  rw [g₁, g₂, g₃, ← hc]
  linear_combination (s₁ * s₂ * s₃) ^ 2 * hP

private lemma liftX_eq (s y : ℚ) (hs : s ≠ 0) : liftX s y = 2 * (s * (s ^ 3 + y)) / s ^ 2 := by
  unfold liftX
  field_simp

private lemma liftX_prod {B l n s₁ s₂ s₃ y₁ y₂ y₃ : ℚ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hs₃ : s₃ ≠ 0) (h₁ : s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 = l ^ 2)
    (h₂ : s₁ ^ 2 * s₂ ^ 2 + s₁ ^ 2 * s₃ ^ 2 + s₂ ^ 2 * s₃ ^ 2 = B - 2 * l * n)
    (hc : -(s₁ * s₂ * s₃) = n) (hy₁ : y₁ = l * s₁ ^ 2 + n) (hy₂ : y₂ = l * s₂ ^ 2 + n)
    (hy₃ : y₃ = l * s₃ ^ 2 + n) :
    liftX s₁ y₁ * liftX s₂ y₂ * liftX s₃ y₃ = -4 * B * (l + s₁ + s₂ + s₃) ^ 2 := by
  have hcore := line_core h₁ h₂ hc
  have hn : n ^ 2 = (s₁ * s₂ * s₃) ^ 2 := by rw [← hc]; ring
  rw [liftX_eq _ _ hs₁, liftX_eq _ _ hs₂, liftX_eq _ _ hs₃, hy₁, hy₂, hy₃]
  calc 2 * (s₁ * (s₁ ^ 3 + (l * s₁ ^ 2 + n))) / s₁ ^ 2 *
        (2 * (s₂ * (s₂ ^ 3 + (l * s₂ ^ 2 + n))) / s₂ ^ 2) *
        (2 * (s₃ * (s₃ ^ 3 + (l * s₃ ^ 2 + n))) / s₃ ^ 2)
      = 8 * ((s₁ * (s₁ ^ 3 + (l * s₁ ^ 2 + n))) * (s₂ * (s₂ ^ 3 + (l * s₂ ^ 2 + n))) *
        (s₃ * (s₃ ^ 3 + (l * s₃ ^ 2 + n)))) / (s₁ * s₂ * s₃) ^ 2 := by
        field_simp
        ring
    _ = 8 * (-(B / 2) * (s₁ * s₂ * s₃) ^ 2 * (l + s₁ + s₂ + s₃) ^ 2) /
        (s₁ * s₂ * s₃) ^ 2 := by rw [hcore, hn]
    _ = -4 * B * (l + s₁ + s₂ + s₃) ^ 2 := by
        field_simp
        ring

private lemma squareClass_neg_four {B : ℚ} (hB : B ≠ 0) :
    squareClass (-4 * B) = squareClass (-B) := by
  rw [show -4 * B = -B * 2 ^ 2 by ring, squareClass_mul_sq (neg_ne_zero.mpr hB) two_ne_zero]

private lemma isDouble_of_lift {B : ℚ} (hB : B ≠ 0) {X Y s : ℚ}
    (hXY : (Curve B).toAffine.Nonsingular X Y) (hs : s ≠ 0) (hX : X = s ^ 2)
    (hsq : IsSquare (liftX s Y) ∨ IsSquare (-4 * B / liftX s Y)) :
    Affine.Point.some X Y hXY ∈ (nsmulAddMonoidHom 2).range := by
  obtain ⟨x, y, _, hy, hxy, he⟩ := double_of_lift hB hs hX (equation_iff.mp hXY.1) hsq
  exact isDouble_of_x_eq hB hXY hy hxy he

private lemma ker_some {B : ℚ} (hB : B ≠ 0) (hBn : ¬IsSquare B) {x y : ℚ}
    {h : (Curve B).toAffine.Nonsingular x y}
    (hP : Affine.Point.some x y h ∈ (descentMap hB).ker) :
    x ≠ 0 ∧ ∃ s : ℚ, s ≠ 0 ∧ x = s ^ 2 := by
  change pointClass (Affine.Point.some x y h) = 1 at hP
  have hx : x ≠ 0 := by
    rintro rfl
    exact hBn ((squareClass_eq_one hB).mp (by simpa [pointClass] using hP))
  obtain ⟨s, hs⟩ := (squareClass_eq_one hx).mp (by simpa [pointClass, hx] using hP)
  refine ⟨hx, s, ?_, by rw [hs, pow_two]⟩
  rintro rfl
  exact hx (by simpa using hs)

-- A point of the kernel which is not a double has lift class `c` modulo the class of `-B`.
private lemma kernel_class {B : ℚ} (hB : B ≠ 0) {c : ℤ}
    (hdual : ∀ x y : ℚ, x ≠ 0 → OnCurve (-4 * B) x y → ∃ (d : ℤ) (t : ℚ), (d = 1 ∨ d = c) ∧
      t ≠ 0 ∧ (x = (d : ℚ) * t ^ 2 ∨ -4 * B / x = (d : ℚ) * t ^ 2))
    {x y s : ℚ} (hxy : (Curve B).toAffine.Nonsingular x y) (hs : s ≠ 0) (hx : x = s ^ 2)
    (hn : Affine.Point.some x y hxy ∉ (nsmulAddMonoidHom 2).range) :
    squareClass (liftX s y) = squareClass (c : ℚ) ∨
      squareClass (liftX s y) = squareClass (c : ℚ) * squareClass (-B) := by
  have hon : OnCurve B (s ^ 2) y := hx ▸ equation_iff.mp hxy.1
  have hQ := liftX_ne_zero hB hs hon
  have hD : -4 * B ≠ 0 := mul_ne_zero (by norm_num) hB
  obtain ⟨d, t, hd, ht, hdt⟩ := hdual _ _ hQ (liftX_onCurve hs hon)
  rcases hd with rfl | hdc
  · exfalso
    apply hn
    refine isDouble_of_lift hB hxy hs hx ?_
    rcases hdt with h | h
    · exact .inl ⟨t, by rw [h]; push_cast; ring⟩
    · exact .inr ⟨t, by rw [h]; push_cast; ring⟩
  · rw [hdc] at hdt
    have hc0 : (c : ℚ) ≠ 0 := by
      intro h0
      rcases hdt with h | h
      · exact hQ (by rw [h, h0, zero_mul])
      · exact div_ne_zero hD hQ (by rw [h, h0, zero_mul])
    rcases hdt with h | h
    · left
      rw [h, squareClass_mul_sq hc0 ht]
    · right
      have hcls := congrArg squareClass h
      rw [squareClass_div hD hQ, squareClass_mul_sq hc0 ht, squareClass_neg_four hB] at hcls
      rw [← hcls, mul_comm (squareClass (-B)) (squareClass (liftX s y)), mul_assoc,
        squareClasses_mul_self, mul_one]

private lemma class_combine {a b d c m : SquareClasses} (h : a * b * d = m)
    (ha : a = c ∨ a = c * m) (hb : b = c ∨ b = c * m) : d = 1 ∨ d = m := by
  have hd : d = a * b * m := by
    rw [← h]
    calc d = (a * a) * (b * b) * d := by
          rw [squareClasses_mul_self, squareClasses_mul_self, one_mul, one_mul]
      _ = a * b * (a * b * d) := by rw [mul_mul_mul_comm a a b b, mul_assoc]
  have hc := squareClasses_mul_self c
  have hm := squareClasses_mul_self m
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hd
  · right
    rw [hd, hc, one_mul]
  · left
    rw [hd, ← mul_assoc, hc, one_mul, hm]
  · left
    rw [hd, mul_comm c m, mul_assoc m c c, hc, mul_one, hm]
  · right
    rw [hd, mul_mul_mul_comm, hc, hm, one_mul, one_mul]

private lemma classes_of_prod {B a b c k : ℚ} (hB : B ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a * b * c = -4 * B * k ^ 2) :
    squareClass a * squareClass b * squareClass c = squareClass (-B) := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (mul_ne_zero ha hb) hc (by rw [h]; ring)
  rw [← squareClass_mul ha hb, ← squareClass_mul (mul_ne_zero ha hb) hc, h,
    show -4 * B * k ^ 2 = -B * (2 * k) ^ 2 by ring,
    squareClass_mul_sq (neg_ne_zero.mpr hB) (mul_ne_zero two_ne_zero hk)]

-- The lifts of three collinear points of the kernel have product in the class of `-B`.
private lemma line_classes {B : ℚ} (hB : B ≠ 0) {x₁ y₁ x₂ y₂ s₁ s₂ s₃ : ℚ}
    (h₁ : (Curve B).toAffine.Equation x₁ y₁) (h₂ : (Curve B).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (Curve B).toAffine.negY x₂ y₂))
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hs₃ : s₃ ≠ 0) (hx₁ : x₁ = s₁ ^ 2) (hx₂ : x₂ = s₂ ^ 2)
    (hx₃ : (Curve B).toAffine.addX x₁ x₂ ((Curve B).toAffine.slope x₁ x₂ y₁ y₂) = s₃ ^ 2) :
    ∃ σ : ℚ, σ ^ 2 = 1 ∧
      squareClass (liftX (σ * s₁) y₁) * squareClass (liftX (σ * s₂) y₂) *
        squareClass (liftX (-(σ * s₃)) ((Curve B).toAffine.addY x₁ x₂ y₁
          ((Curve B).toAffine.slope x₁ x₂ y₁ y₂))) = squareClass (-B) := by
  have h₃ := Affine.equation_add h₁ h₂ hxy
  obtain ⟨l, hl⟩ : ∃ l, (Curve B).toAffine.slope x₁ x₂ y₁ y₂ = l := ⟨_, rfl⟩
  have hX3 : (Curve B).toAffine.addX x₁ x₂ l = l ^ 2 - x₁ - x₂ := by
    change l ^ 2 + 0 * l - 0 - x₁ - x₂ = _
    ring
  have hY3 : (Curve B).toAffine.addY x₁ x₂ y₁ l = -(l * (l ^ 2 - x₁ - x₂ - x₁) + y₁) := by
    change -(l * ((Curve B).toAffine.addX x₁ x₂ l - x₁) + y₁) -
      0 * (Curve B).toAffine.addX x₁ x₂ l - 0 = _
    rw [hX3]
    ring
  have hy₂ : y₂ = l * x₂ + (y₁ - l * x₁) := by
    by_cases hx : x₁ = x₂
    · have hy := Affine.Y_eq_of_Y_ne h₁ h₂ hx (fun h ↦ hxy ⟨hx, h⟩)
      rw [← hx, ← hy]
      ring
    · rw [← hl, Affine.slope_of_X_ne hx]
      have hdiv : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
      linear_combination hdiv
  have key : ∀ z : ℚ, z ^ 3 - l ^ 2 * z ^ 2 + (2 * x₁ * l ^ 2 - 2 * y₁ * l + B) * z -
      (x₁ * l - y₁) ^ 2 = (z - x₁) * (z - x₂) * (z - (l ^ 2 - x₁ - x₂)) := by
    intro z
    have hh := congrArg (Polynomial.eval z) (Affine.addPolynomial_slope h₁ h₂ hxy)
    rw [hl, hX3, Affine.addPolynomial_eq] at hh
    simp [Cubic.toPoly] at hh
    linear_combination -hh
  rw [hl] at hx₃ h₃ ⊢
  rw [hY3]
  rw [hX3] at hx₃ h₃
  rw [hY3] at h₃
  subst hx₁ hx₂
  have k0 := key 0
  have k1 := key 1
  have he1 : s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 = l ^ 2 := by linear_combination -hx₃
  have he2 : s₁ ^ 2 * s₂ ^ 2 + s₁ ^ 2 * s₃ ^ 2 + s₂ ^ 2 * s₃ ^ 2 =
      B - 2 * l * (y₁ - l * s₁ ^ 2) := by
    linear_combination k0 - k1 - (s₁ ^ 2 + s₂ ^ 2) * hx₃
  have he3 : (s₁ * s₂ * s₃) ^ 2 = (y₁ - l * s₁ ^ 2) ^ 2 := by
    linear_combination k0 - s₁ ^ 2 * s₂ ^ 2 * hx₃
  have hY : -(l * (l ^ 2 - s₁ ^ 2 - s₂ ^ 2 - s₁ ^ 2) + y₁) =
      -(l * s₃ ^ 2 + (y₁ - l * s₁ ^ 2)) := by
    linear_combination -l * hx₃
  rw [hY]
  have hon₁ : OnCurve B (s₁ ^ 2) y₁ := equation_iff.mp h₁
  have hon₂ : OnCurve B (s₂ ^ 2) y₂ := equation_iff.mp h₂
  have hon₃ : OnCurve B (s₃ ^ 2) (l * s₃ ^ 2 + (y₁ - l * s₁ ^ 2)) := by
    have h := equation_iff.mp h₃
    unfold OnCurve at h ⊢
    rw [hx₃] at h
    linear_combination h
  have hneg : ∀ {s y : ℚ}, OnCurve B (s ^ 2) y → OnCurve B ((-s) ^ 2) y := fun h ↦ by
    rwa [neg_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he3 with hc | hc
  · refine ⟨-1, by norm_num, ?_⟩
    simp only [neg_one_mul, neg_neg]
    have e := liftX_neg_neg (-s₃) (l * s₃ ^ 2 + (y₁ - l * s₁ ^ 2))
    rw [neg_neg] at e
    rw [e]
    refine classes_of_prod hB (liftX_ne_zero hB (neg_ne_zero.mpr hs₁) (hneg hon₁))
      (liftX_ne_zero hB (neg_ne_zero.mpr hs₂) (hneg hon₂))
      (liftX_ne_zero hB (neg_ne_zero.mpr hs₃) (hneg hon₃))
      (liftX_prod (l := l) (n := y₁ - l * s₁ ^ 2) (neg_ne_zero.mpr hs₁)
        (neg_ne_zero.mpr hs₂) (neg_ne_zero.mpr hs₃)
        (by linear_combination he1) (by linear_combination he2) (by linear_combination hc)
        (by ring) (by rw [neg_sq]; exact hy₂) (by ring))
  · refine ⟨1, by norm_num, ?_⟩
    simp only [one_mul]
    rw [liftX_neg_neg]
    exact classes_of_prod hB (liftX_ne_zero hB hs₁ hon₁) (liftX_ne_zero hB hs₂ hon₂)
      (liftX_ne_zero hB hs₃ hon₃)
      (liftX_prod hs₁ hs₂ hs₃ he1 he2 (by linear_combination -hc) (by ring) hy₂ rfl)

-- The sum of two kernel points which are not doubles is a double.
private lemma pair_double {B : ℚ} (hB : B ≠ 0) (hBn : ¬IsSquare B) {C : SquareClasses}
    (hK : ∀ {x y s : ℚ} (hxy : (Curve B).toAffine.Nonsingular x y), s ≠ 0 → x = s ^ 2 →
      Affine.Point.some x y hxy ∉ (nsmulAddMonoidHom 2).range →
      squareClass (liftX s y) = C ∨ squareClass (liftX s y) = C * squareClass (-B))
    {P Q : (Curve B).toAffine.Point} (hP : P ∈ (descentMap hB).ker)
    (hQ : Q ∈ (descentMap hB).ker) (hP' : P ∉ (nsmulAddMonoidHom 2).range)
    (hQ' : Q ∉ (nsmulAddMonoidHom 2).range) : P + Q ∈ (nsmulAddMonoidHom 2).range := by
  have hPQ : P + Q ∈ (descentMap hB).ker := add_mem hP hQ
  cases P with
  | zero =>
    exact (hP' ⟨0, by simp [← Affine.Point.zero_def]⟩).elim
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      exact (hQ' ⟨0, by simp [← Affine.Point.zero_def]⟩).elim
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = (Curve B).toAffine.negY x₂ y₂
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        exact zero_mem _
      obtain ⟨_, s₁, hs₁, hx₁⟩ := ker_some hB hBn hP
      obtain ⟨_, s₂, hs₂, hx₂⟩ := ker_some hB hBn hQ
      rw [Affine.Point.add_some hxy] at hPQ ⊢
      obtain ⟨_, s₃, hs₃, hx₃⟩ := ker_some hB hBn hPQ
      obtain ⟨σ, hσ, hcl⟩ := line_classes hB h₁.1 h₂.1 hxy hs₁ hs₂ hs₃ hx₁ hx₂ hx₃
      have hσ0 : σ ≠ 0 := by
        rintro rfl
        norm_num at hσ
      have hsq (s : ℚ) : (σ * s) ^ 2 = s ^ 2 := by rw [mul_pow, hσ, one_mul]
      have h1 := hK h₁ (mul_ne_zero hσ0 hs₁) (by rw [hsq]; exact hx₁) hP'
      have h2 := hK h₂ (mul_ne_zero hσ0 hs₂) (by rw [hsq]; exact hx₂) hQ'
      have h3 := class_combine hcl h1 h2
      have hs₃' : -(σ * s₃) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hσ0 hs₃)
      have hon : OnCurve B ((-(σ * s₃)) ^ 2) ((Curve B).toAffine.addY x₁ x₂ y₁
          ((Curve B).toAffine.slope x₁ x₂ y₁ y₂)) := by
        rw [neg_sq, hsq, ← hx₃]
        exact equation_iff.mp (Affine.equation_add h₁.1 h₂.1 hxy)
      have hL := liftX_ne_zero hB hs₃' hon
      have hD : -4 * B ≠ 0 := mul_ne_zero (by norm_num) hB
      refine isDouble_of_lift hB _ hs₃' (by rw [neg_sq, hsq]; exact hx₃) ?_
      rcases h3 with h3 | h3
      · exact .inl ((squareClass_eq_one hL).mp h3)
      · right
        apply (squareClass_eq_one (div_ne_zero hD hL)).mp
        rw [squareClass_div hD hL, h3, squareClass_neg_four hB, squareClasses_mul_self]

private lemma rank_le_three {G : Type*} [AddCommGroup G] [Module.Finite ℤ G] {T : G}
    (hT : 2 • T = 0) (hT' : T ∉ (nsmulAddMonoidHom (α := G) 2).range)
    [Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range)]
    (hcard : Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) ≤ 24) :
    Module.finrank ℤ G ≤ 3 := by
  have h := two_mul_two_pow_finrank_le_card hT hT'
  by_contra! hr
  have hc : 2 ^ 4 ≤ 2 ^ Module.finrank ℤ G := Nat.pow_le_pow_right (by decide) hr
  omega

private lemma rank_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : OddCases p q) : Module.finrank ℤ (Curve (-(2 * p * q : ℚ))).toAffine.Point ≤ 3 := by
  classical
  let B := -(2 * p * q : ℚ)
  let W := (Curve B).toAffine
  have hBneg : B < 0 := neg_neg_of_pos
    (mul_pos (mul_pos (by norm_num) (by exact_mod_cast hp.pos)) (by exact_mod_cast hq.pos))
  have hB := hBneg.ne
  have hBn : ¬IsSquare B := fun hs ↦ hBneg.not_ge hs.nonneg
  obtain ⟨L, hL1, hLlen, hL⟩ := orig_list hp hq hpq h
  obtain ⟨hfin, hcard⟩ := descentMap_bound_of_list hB L hL1 hL
  obtain ⟨c, hc⟩ := dual_list hp hq h
  have h8 : -4 * B = 8 * p * q := by
    dsimp only [B]
    ring
  have hdual : ∀ x y : ℚ, x ≠ 0 → OnCurve (-4 * B) x y → ∃ (d : ℤ) (t : ℚ),
      (d = 1 ∨ d = c) ∧ t ≠ 0 ∧ (x = (d : ℚ) * t ^ 2 ∨ -4 * B / x = (d : ℚ) * t ^ 2) := by
    rw [h8]
    exact hc
  let H := (nsmulAddMonoidHom (α := W.Point) 2).range
  let K := (descentMap hB).ker
  have hHK : H ≤ K := by
    intro P hP
    obtain ⟨Q, hQ⟩ := AddMonoidHom.mem_range.mp hP
    change 2 • Q = P at hQ
    change descentMap hB P = 0
    rw [← hQ, two_nsmul, map_add]
    exact squareClasses_mul_self (pointClass Q)
  have hpair : ∀ P ∈ K, ∀ Q ∈ K, P ∉ H → Q ∉ H → P + Q ∈ H := fun P hP Q hQ hP' hQ' ↦
    pair_double hB hBn (fun hxy hs hx hn ↦ kernel_class hB hdual hxy hs hx hn) hP hQ hP' hQ'
  let f : K ⧸ H.addSubgroupOf K → Fin 2 := fun z ↦ if z = 0 then 0 else 1
  have hf : Function.Injective f := by
    intro z₁ z₂ hz
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z₁
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective z₂
    by_cases ha : (a : K ⧸ H.addSubgroupOf K) = 0 <;>
      by_cases hb : (b : K ⧸ H.addSubgroupOf K) = 0
    · rw [ha, hb]
    · simp [f, ha, hb] at hz
    · simp [f, ha, hb] at hz
    · have ha' : (a : W.Point) ∉ H := fun h ↦
        ha ((QuotientAddGroup.eq_zero_iff a).mpr (AddSubgroup.mem_addSubgroupOf.mpr h))
      have hb' : (b : W.Point) ∉ H := fun h ↦
        hb ((QuotientAddGroup.eq_zero_iff b).mpr (AddSubgroup.mem_addSubgroupOf.mpr h))
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have hab := hpair a a.2 b b.2 ha' hb'
      have h2a : (a : W.Point) + a ∈ H := ⟨a, two_nsmul _⟩
      have he : ((-a + b : K) : W.Point) = ((a : W.Point) + b) - ((a : W.Point) + a) := by
        push_cast
        abel
      rw [he]
      exact sub_mem hab h2a
  have : Finite (K ⧸ H.addSubgroupOf K) := Finite.of_injective f hf
  have hrel : H.relIndex K ≤ 2 := by
    change (H.addSubgroupOf K).index ≤ 2
    rw [AddSubgroup.index_eq_card]
    exact (Nat.card_le_card_of_injective f hf).trans (by simp)
  have hrel0 : H.relIndex K ≠ 0 := by
    change (H.addSubgroupOf K).index ≠ 0
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_pos.ne'
  have hK : K.index = Nat.card (descentMap hB).range := AddSubgroup.index_ker _
  have hK0 : K.index ≠ 0 := by
    rw [hK]
    exact Nat.card_pos.ne'
  have hidx := AddSubgroup.relIndex_mul_index hHK
  have hH0 : H.index ≠ 0 := by
    rw [← hidx]
    exact mul_ne_zero hrel0 hK0
  have hH24 : H.index ≤ 24 := by
    rw [← hidx, hK]
    calc H.relIndex K * Nat.card (descentMap hB).range ≤ 2 * (2 * 6) :=
          Nat.mul_le_mul hrel (hcard.trans (by omega))
      _ = 24 := by norm_num
  have : (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex := ⟨hH0⟩
  have hcard' : Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) ≤ 24 := by
    rw [← AddSubgroup.index_eq_card]
    exact hH24
  have : Module.Finite ℤ W.Point := finite_of_finite_mod_two hB
  refine rank_le_three (T := torsionPoint hB) (by rw [two_nsmul, torsion_add_self]) ?_ hcard'
  intro ht
  have hk := hHK ht
  change pointClass (torsionPoint hB) = 1 at hk
  exact hBn ((squareClass_eq_one hB).mp (pointClass_torsion hB ▸ hk))

end MetaMathlibExt.TwoPQOddRank

namespace MetaMathlibExt

@[expose] public section

/-- **Odd-rank curves y² = x³ − 2pqx: rank one or three cases.** Let $p \ne q$ be primes and let
$E$ be the elliptic curve $y^2 = x^3 - 2pqx$ over $\mathbb{Q}$, and write
$\left(\frac{p}{q}\right)$ for the Legendre symbol. Suppose that $p \equiv q \equiv 1 \pmod 8$
and $\left(\frac{p}{q}\right) = -1$, or that $p \equiv q \equiv 7 \pmod 8$, or that
$p \equiv 1 \pmod 8$, $q \equiv 3, 5$ or $7 \pmod 8$ and $\left(\frac{p}{q}\right) = 1$. If the
rank of the group $E(\mathbb{Q})$ of rational points is odd, then it equals $1$ or $3$.

The odd-rank hypothesis stands for the parity conjecture for $E$.

Source: Renz Jimwel Mina and Jerico Bacani, *Rank of the Elliptic Curve y^2=x^3-2pqx*,
INTEGERS 26 (2026), Article A51, Theorem 1 (ii) (`integers-2026-A51-thm-1`). -/
public theorem finrank_point_two_mul_mul_eq_one_or_three {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (E : WeierstrassCurve ℚ)
    (hE : E = ⟨0, 0, 0, -(2 * p * q : ℚ), 0⟩)
    (hcase : (p % 8 = 1 ∧ q % 8 = 1 ∧ jacobiSym p q = -1) ∨ (p % 8 = 7 ∧ q % 8 = 7) ∨
      (p % 8 = 1 ∧ q % 8 ∈ [3, 5, 7] ∧ jacobiSym p q = 1))
    (hparity : Odd (Module.finrank ℤ E.toProjective.Point)) :
    Module.finrank ℤ E.toProjective.Point = 1 ∨ Module.finrank ℤ E.toProjective.Point = 3 := by
  subst E
  have erank := (WeierstrassCurve.Projective.Point.toAffineAddEquiv
    (TwoPQDescent.Curve (-(2 * p * q : ℚ))).toProjective).toIntLinearEquiv.finrank_eq
  rw [erank] at hparity ⊢
  have hle := TwoPQOddRank.rank_bound hp hq hpq hcase
  suffices ∀ n : ℕ, n ≤ 3 → Odd n → n = 1 ∨ n = 3 from this _ hle hparity
  rintro n hn ⟨k, hk⟩
  omega

end

end MetaMathlibExt
