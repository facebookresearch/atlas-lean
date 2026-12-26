/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.ZhangZagier
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Polynomial.Basic

/-!
# Doche's lower bound for integral Zhang–Zagier heights

For every real `H < 0.24824`, only finitely many algebraic integers have Zhang–Zagier height
at most `H`.

## References

* [C. Doche, *On the spectrum of the Zhang-Zagier height*
  (pp. 419–430)][doche2001spectrum] (not read; unverified).
* [V. Flammang, *On the Zhang–Zagier measure*
  (§1, before Theorem 1)][flammang2018measure] (not read; unverified).
* [T. S. Tomar, *A lower bound for the essential minimum of the Zhang–Zagier height*
  (Table 1)][tomar2026zhangzagier], for the first four factors of the certificate.
* teorth/optimizationproblems, `constants/82a.md` (not read; unverified).
-/

namespace MathlibExt.NumberTheory.Height

open Polynomial

-- Horner evaluation, with coefficients in ascending order.
private def hor {R : Type*} [Ring R] (x : R) : List ℤ → R
  | [] => 0
  | a :: p => (a : R) + x * hor x p

private def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: plus p q

private lemma hor_plus {R : Type*} [Ring R] (x : R) (p q : List ℤ) :
    hor x (plus p q) = hor x p + hor x q := by
  induction p generalizing q with
  | nil => simp [plus, hor]
  | cons a p ih => cases q <;> simp [plus, hor, ih, mul_add]; abel

private def sc (n : ℤ) (p : List ℤ) := p.map (n * ·)

private lemma hor_sc {R : Type*} [CommRing R] (x : R) (n : ℤ) (p : List ℤ) :
    hor x (sc n p) = n * hor x p := by
  induction p with
  | nil => simp [sc, hor]
  | cons a p ih => simp only [sc, List.map_cons, hor, Int.cast_mul] at *; rw [ih]; ring

private def lin (a b : ℤ) (p : List ℤ) := plus (sc a p) (0 :: sc b p)

private lemma hor_lin (x : ℝ) (a b : ℤ) (p : List ℤ) :
    hor x (lin a b p) = (a + b * x) * hor x p := by
  simp [lin, hor_plus, hor_sc, hor]; ring

-- Homogenize the affine change t = (a + b * x) / d to use integer arithmetic.
private def substLin (a b d : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => plus [c * d ^ (p.length + 1)] (lin a b (substLin a b d p))

private lemma hor_substLin (x : ℝ) (a b d : ℤ) (hd : 0 < d) (p : List ℤ) :
    hor x (substLin a b d p) = (d : ℝ) ^ p.length * hor ((a + b * x) / d) p := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  induction p with
  | nil => simp [substLin, hor]
  | cons c p ih => simp [substLin, hor_plus, hor_lin, hor, ih, pow_succ]; field_simp

-- On the unit interval, x * y ≤ max 0 y.
private def top : List ℤ → ℤ
  | [] => 0
  | a :: p => a + max 0 (top p)

private lemma hor_le_top {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (p : List ℤ) :
    hor x p ≤ (top p : ℝ) := by
  induction p with
  | nil => simp [hor, top]
  | cons a p ih =>
    simp only [hor, top, Int.cast_add, add_le_add_iff_left, Int.cast_max, Int.cast_zero]
    exact (mul_le_mul_of_nonneg_left (ih.trans (le_max_right _ _)) hx).trans
      (mul_le_of_le_one_left (le_max_left _ _) hx')

private lemma cell_nonpos (a b d : ℤ) (hd : 0 < d) (hb : 0 < b) (p : List ℤ)
    (h : top (substLin a b d p) ≤ 0) (t : ℝ) (hl : (a : ℝ) ≤ d * t) (hu : d * t ≤ a + b) :
    hor t p ≤ 0 := by
  let x := (d * t - a) / b
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) hb'.le
  have hx1 : x ≤ 1 := (div_le_one hb').mpr (by linarith)
  have he : (a + b * x) / d = t := by dsimp [x]; field_simp; ring
  have hh := hor_le_top hx0 hx1 (substLin a b d p)
  rw [hor_substLin x a b d hd, he] at hh
  exact nonpos_of_mul_nonpos_right (hh.trans (by exact_mod_cast h)) (pow_pos hd' _)

private abbrev S : ℤ := 281474976710656
private abbrev M : ℤ := 1000000000
-- A tangent majorizes log y by s * y - 1 - log s, with s = 2 ^ k (129 / 128) ^ j.
private def slope (k : ℤ) (j : ℕ) : ℤ := ⌈(S : ℚ) * (2 : ℚ) ^ k * (129 / 128 : ℚ) ^ j⌉
private def bias (k : ℤ) (j : ℕ) : ℤ :=
  -M - k * (if 0 ≤ k then 693147180 else 693147181) - j * 7782140

private lemma line_bound (k : ℤ) (j : ℕ) {y : ℝ} (hy : 0 < y) :
    (M : ℝ) * S * Real.log y ≤ M * slope k j * y + S * bias k j := by
  let s := (2 : ℝ) ^ k * (129 / 128 : ℝ) ^ j
  have hs : 0 < s := by dsimp [s]; positivity
  have hup : S * s ≤ (slope k j : ℝ) := by
    let q : ℚ := (S : ℚ) * (2 : ℚ) ^ k * (129 / 128 : ℚ) ^ j
    have hq : (q : ℝ) ≤ (((⌈q⌉ : ℤ) : ℚ) : ℝ) := Rat.cast_le.mpr (Int.le_ceil q)
    push_cast [q] at hq
    simpa [s, slope, q, mul_assoc] using hq
  have e := Real.log_le_sub_one_of_pos (mul_pos hs hy)
  rw [Real.log_mul hs.ne' hy.ne'] at e
  dsimp [s] at e
  rw [Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_pow] at e
  have hj : 7782140 / 1000000000 < Real.log (129 / 128) := by
    have h := Real.sum_range_le_log_div (x := 1 / 257) (by norm_num) (by norm_num) 2
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  have hj' := mul_le_mul_of_nonneg_left hj.le (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  have hy' := mul_le_mul_of_nonneg_right hup hy.le
  simp only [bias, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  split
  next h =>
      have hk := mul_le_mul_of_nonneg_left
        (show 693147180 / 1000000000 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
        (show (0 : ℝ) ≤ k by exact_mod_cast h)
      dsimp [s] at hy'
      push_cast
      norm_num at *
      linarith only [e, hy', hk, hj']
  next h =>
      have hk := mul_le_mul_of_nonpos_left
        (show Real.log 2 ≤ 693147181 / 1000000000 by linarith [Real.log_two_lt_d9])
        (Int.cast_nonpos.mpr (le_of_lt (lt_of_not_ge h)) : (k : ℝ) ≤ 0)
      dsimp [s] at hy'
      push_cast
      norm_num at *
      linarith only [e, hy', hk, hj']

private abbrev Factors := List (List ℤ × ℕ)
private abbrev TangentCodes := List ℤ
private abbrev Pieces := List (ℕ × TangentCodes)
private abbrev denom : ℕ := 1048576
private abbrev grid : ℤ := 4096

private noncomputable def logs (t : ℝ) : Factors → ℝ
  | [] => 0
  | (p, n) :: ds => (n : ℝ) * Real.log (hor t p) + logs t ds

-- Coefficients of the weighted tangent majorant, scaled by M * S. Each code is 100 * k + j.
private def major : Factors → TangentCodes → List ℤ
  | [], _ => [496490000 * S * denom]
  | (p, n) :: ps, ks =>
    let code := ks.headD 0
    let k := code / 100
    let j := (code % 100).toNat
    plus (sc (n * M * slope k j) p) (plus [n * S * bias k j] (major ps ks.tail))

private lemma major_spec (ds : Factors) (ks : TangentCodes) (t : ℝ)
    (hp : ∀ e ∈ ds, 0 < hor t e.1) :
    (M : ℝ) * S * (logs t ds + 0.49649 * denom) ≤ hor t (major ds ks) := by
  induction ds generalizing ks with
  | nil => norm_num [major, logs, hor]
  | cons e ds ih =>
    rcases e with ⟨p, n⟩
    have h := line_bound (ks.headD 0 / 100) ((ks.headD 0 % 100).toNat)
      (hp _ (List.mem_cons_self ..))
    have hi := ih ks.tail (fun e he => hp e (List.mem_cons_of_mem _ he))
    have hn := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simp only [major, logs, hor_plus, hor_sc, hor, mul_zero, add_zero]
    push_cast at hn ⊢
    linarith only [hn, hi]

-- Each row supplies the right endpoint (in grid units) and the tangents on that cell.
private def check (ds : Factors) (a : ℕ) : Pieces → Bool
  | [] => false
  | (b, ks) :: ps =>
    a < b && top (substLin a ((b : ℤ) - a) grid (major ds ks)) ≤ 0 &&
      (b == grid.toNat || check ds b ps)

private lemma check_spec (ds : Factors) (a : ℕ) (ps : Pieces) (h : check ds a ps)
    (t : ℝ) (hp : ∀ e ∈ ds, 0 < hor t e.1) (hl : a ≤ grid * t) (hu : grid * t ≤ grid) :
    logs t ds ≤ -(0.49649 * denom) := by
  induction ps generalizing a with
  | nil => simp [check] at h
  | cons e ps ih =>
    rcases e with ⟨b, ks⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hb : grid * t ≤ b
    · have hr : ((a : ℤ) : ℝ) + ((b : ℤ) - (a : ℤ) : ℤ) = (b : ℝ) := by push_cast; ring
      have h0 := cell_nonpos (a : ℤ) ((b : ℤ) - a) grid (by decide) (by have := h.1.1; omega) _
        h.1.2 t (by exact_mod_cast hl) (hr ▸ hb)
      have hle := (major_spec ds ks t hp).trans h0
      linarith
    · have hor : b == grid.toNat ∨ check ds b ps := by simpa using h.2
      rcases hor with he | he
      · have heq : b = 4096 := by simpa [grid] using he
        subst b; norm_num at hb hu; linarith
      · exact ih b he (le_of_not_ge hb)

-- On the unit circle w = z(1 - z) satisfies w² = (3t - t²)w - t for t = ‖1 - z‖².
private def splitVal (t : ℝ) : List ℤ → ℝ × ℝ
  | [] => (0, 0)
  | a :: p => let (u, v) := splitVal t p; (a - t * v, u + (3 * t - t ^ 2) * v)

private lemma splitValue {t : ℝ} {w : ℂ} (hw : w ^ 2 = ((3 * t - t ^ 2 : ℝ) : ℂ) * w - t)
    (p : List ℤ) : hor w p = ((splitVal t p).1 : ℂ) + (splitVal t p).2 * w := by
  induction p with
  | nil => simp [hor, splitVal]
  | cons a p ih =>
    simp only [hor, splitVal, ih, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    push_cast at hw ⊢
    linear_combination (↑(splitVal t p).2 : ℂ) * hw

private def sqTerm (t : ℝ) (p : List ℤ) :=
  let (u, v) := splitVal t p
  u ^ 2 + (3 * t - t ^ 2) * u * v + t * v ^ 2

private lemma circle_identity (z : ℂ) (hz : ‖z‖ = 1) (p : List ℤ) :
    ‖hor (z * (1 - z)) p‖ ^ 2 = sqTerm (‖1 - z‖ ^ 2) p := by
  let t := ‖1 - z‖ ^ 2
  let w := z * (1 - z)
  have hunit : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
    simpa only [Complex.normSq_apply, pow_two] using h
  have ht : t = 2 - 2 * z.re := by
    dsimp [t]; rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    linear_combination hunit
  have hw : Complex.normSq w = t := by simp [w, t, map_mul, ← Complex.sq_norm, hz]
  have htrace : 2 * w.re = 3 * t - t ^ 2 := by
    simp only [w, ht, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    linear_combination 2 * hunit
  have hu := Complex.normSq_apply w
  rw [hw] at hu
  have he : w ^ 2 = ((3 * t - t ^ 2 : ℝ) : ℂ) * w - t := by
    rw [← htrace]; apply Complex.ext <;> simp [pow_two] <;> linarith only [hu]
  change ‖hor w p‖ ^ 2 = sqTerm t p
  rw [splitValue he p, Complex.sq_norm, Complex.normSq_apply]
  simp only [sqTerm, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_im, Complex.mul_im, zero_add, add_zero]
  rw [← htrace]
  linear_combination - (splitVal t p).2 ^ 2 * hu

private def evalFactors {R : Type*} [CommRing R] (w : R) : Factors → R
  | [] => 1
  | (p, n) :: ps => hor w p ^ n * evalFactors w ps

private lemma map_hor {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (w : R) (p : List ℤ) :
    f (hor w p) = hor (f w) p := by induction p <;> simp_all [hor]

private lemma map_factors {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (w : R)
    (ds : Factors) : f (evalFactors w ds) = evalFactors (f w) ds := by
  induction ds with
  | nil => simp [evalFactors]
  | cons e ds ih => rcases e with ⟨p, n⟩; simp [evalFactors, ih, map_hor]

private lemma log_of_nonzero {w : ℂ} (ds : Factors) (pos : ∀ e ∈ ds, 0 < e.2)
    (hn : evalFactors w ds ≠ 0) :
    (∀ e ∈ ds, 0 < ‖hor w e.1‖ ^ 2) ∧
    Real.log (‖evalFactors w ds‖ ^ 2) =
      (ds.map fun e => (e.2 : ℝ) * Real.log (‖hor w e.1‖ ^ 2)).sum := by
  induction ds with
  | nil => simp [evalFactors]
  | cons e ds ih =>
    rcases e with ⟨p, n⟩
    change hor w p ^ n * evalFactors w ds ≠ 0 at hn
    have hne : hor w p ≠ 0 := by
      intro e
      exact (left_ne_zero_of_mul hn)
        (by rw [e, zero_pow (show n ≠ 0 from (pos (p, n) (by simp)).ne')])
    obtain ⟨hpos, hlog⟩ := ih (fun e he => pos e (by simp [he])) (right_ne_zero_of_mul hn)
    constructor
    · simpa [hpos, hne] using (show 0 < ‖hor w p‖ ^ 2 ∧ ∀ e ∈ ds, 0 < ‖hor w e.1‖ ^ 2 from
        ⟨sq_pos_of_pos (norm_pos_iff.mpr hne), hpos⟩)
    · have htail : 0 < ‖evalFactors w ds‖ := norm_pos_iff.mpr (right_ne_zero_of_mul hn)
      simp only [evalFactors, norm_mul, norm_pow, mul_pow, List.map_cons, List.sum_cons]
      rw [Real.log_mul (by positivity) (by positivity), ← pow_mul, Nat.mul_comm, pow_mul,
        Real.log_pow, hlog]

private lemma logs_append (ds es : Factors) (t : ℝ) : logs t (ds++es) = logs t ds + logs t es := by
  induction ds with
  | nil => simp [logs]
  | cons e ds ih => cases e; simp [logs, ih, add_assoc]

private lemma hor_append (x : ℝ) (p q : List ℤ) :
    hor x (p ++ q) = hor x p + x ^ p.length * hor x q := by
  induction p with
  | nil => simp [hor]
  | cons a p ih => simp [hor, ih, pow_succ]; ring

private lemma reverse_eval {t : ℝ} (ht : 0 < t) (p : List ℤ) :
    hor t p = t ^ (p.length - 1) * hor t⁻¹ p.reverse := by
  induction p with
  | nil => simp [hor]
  | cons a p ih =>
    simp only [hor, List.length_cons, Nat.add_sub_cancel, List.reverse_cons, hor_append,
      List.length_reverse, mul_zero, add_zero, inv_pow]
    cases p with
    | nil => simp [hor]
    | cons b p =>
      rw [ih]
      simp only [List.length_cons, Nat.add_sub_cancel, pow_succ, mul_add]
      field_simp; ring

private def revF (ds : Factors) : Factors := ds.map fun (p, n) => (p.reverse, n)
private def degSum : Factors → ℕ
  | [] => 0
  | (p, n) :: ds => (p.length - 1) * n + degSum ds

private lemma reverse_logs (ds : Factors) {t : ℝ} (ht : 0 < t)
    (hp : ∀ e ∈ ds, 0 < hor t e.1) : (∀ e ∈ revF ds, 0 < hor t⁻¹ e.1) ∧
    logs t ds = logs t⁻¹ (revF ds) + degSum ds * Real.log t := by
  induction ds with
  | nil => simp [revF, logs, degSum]
  | cons e ds ih =>
    rcases e with ⟨p, n⟩
    obtain ⟨ha, hb⟩ := ih fun e he => hp e (by simp [he])
    have ho : 0 < hor t p := hp (p, n) (by simp)
    have he := reverse_eval ht p
    rw [he] at ho
    have hr := pos_of_mul_pos_right ho (pow_nonneg ht.le _)
    change (∀ e ∈ (p.reverse, n) :: revF ds, 0 < hor t⁻¹ e.1) ∧ _
    refine ⟨by simpa using And.intro hr ha, ?_⟩
    change n * Real.log (hor t p) + logs t ds =
      n * Real.log (hor t⁻¹ p.reverse) + logs t⁻¹ (revF ds) + _
    rw [hb, he, Real.log_mul (pow_ne_zero _ ht.ne') hr.ne', Real.log_pow]
    simp only [degSum, Nat.cast_add, Nat.cast_mul]; ring

private lemma logs_correspond (z : ℂ) (hz : ‖z‖ = 1) (ds qs : Factors)
    (hr : List.Forall₂
      (fun e f => e.2 = f.2 ∧ sqTerm (‖1 - z‖ ^ 2) e.1 = hor (‖1 - z‖ ^ 2) f.1) ds qs)
    (hn : ∀ e ∈ ds, 0 < ‖hor (z * (1 - z)) e.1‖ ^ 2) :
    (∀ e ∈ qs, 0 < hor (‖1 - z‖ ^ 2) e.1) ∧
    (ds.map fun e => (e.2 : ℝ) * Real.log (‖hor (z * (1 - z)) e.1‖ ^ 2)).sum =
      logs (‖1 - z‖ ^ 2) qs := by
  induction hr with
  | nil => simp [logs]
  | @cons e f ds qs h hr ih =>
    obtain ⟨hf, ih⟩ := ih fun e he => hn e (by simp [he])
    obtain ⟨p, n⟩ := e; obtain ⟨q, m⟩ := f
    have he := (circle_identity z hz p).trans h.2
    have hp := hn (p, n) (by simp)
    constructor
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact he ▸ hp
      · exact hf e he'
    · change n * Real.log (‖hor (z * (1 - z)) p‖ ^ 2) + _ = m * Real.log (hor (‖1 - z‖ ^ 2) q) + _
      rw [he, show n = m from h.1]; exact congrArg (_ + ·) ih
-- Squared absolute values on the circle, as polynomials in t.
private def insideSq : Factors := [
  ([0, 1], 253410),
  ([1, -2, 1], 199486),
  ([1, -8, 27, -55, 76, -65, 33, -9, 1], 7862),
  ([1, -16, 113, -480, 1428, -3283, 6158, -9546, 12042, -12029, 9276, -5402, 2320, -710,
    146, -18, 1], 2577),
  ([1, -14, 80, -234, 350, -214, 29, 99, -1948, 7777, -15472, 19080, -15885, 9240, -3774,
    1061, -195, 21, -1], 338),
  ([1, -16, 104, -330, 368, 900, -4019, 6096, -1984, -8802, 19220, -21884, 16666, -9032,
    3524, -972, 180, -20, 1], 555),
  ([1, -12, 55, -108, -7, 557, -1567, 2567, -2852, 2223, -1216, 457, -112, 16, -1], 646),
  ([1, -12, 62, -204, 597, -1767, 4517, -8812, 12742, -13648, 10839, -6349, 2701, -809,
    161, -19, 1], 168),
  ([1, -14, 87, -330, 916, -2135, 4431, -7918, 11394, -12548, 10291, -6183, 2673, -807,
    161, -19, 1], 364),
  ([1, -14, 86, -310, 736, -1191, 1205, -290, -1479, 3178, -3688, 2839, -1503, 541, -126,
    17, -1], 117),
  ([1, -14, 80, -242, 441, -663, 1491, -3908, 7545, -9913, 9003, -5739, 2569, -792, 160,
    -19, 1], 184),
  ([1, -14, 82, -271, 614, -1222, 2566, -5207, 8580, -10460, 9188, -5775, 2572, -792, 160,
    -19, 1], 65),
  ([1, -16, 118, -540, 1714, -3881, 5969, -4766, -3044, 16042, -26699, 28002, -20579,
    10901, -4155, 1112, -198, 21, -1], 340)]

-- Reciprocal polynomials on 1 ≤ t ≤ 4, with the leftover power of 1 / t.
private def outsideSq : Factors := [
  ([1, 0], 253410),
  ([1, -2, 1], 199486),
  ([1, -9, 33, -65, 76, -55, 27, -8, 1], 7862),
  ([1, -18, 146, -710, 2320, -5402, 9276, -12029, 12042, -9546, 6158, -3283, 1428, -480,
    113, -16, 1], 2577),
  ([-1, 21, -195, 1061, -3774, 9240, -15885, 19080, -15472, 7777, -1948, 99, 29, -214,
    350, -234, 80, -14, 1], 338),
  ([1, -20, 180, -972, 3524, -9032, 16666, -21884, 19220, -8802, -1984, 6096, -4019, 900,
    368, -330, 104, -16, 1], 555),
  ([-1, 16, -112, 457, -1216, 2223, -2852, 2567, -1567, 557, -7, -108, 55, -12, 1], 646),
  ([1, -19, 161, -809, 2701, -6349, 10839, -13648, 12742, -8812, 4517, -1767, 597, -204,
    62, -12, 1], 168),
  ([1, -19, 161, -807, 2673, -6183, 10291, -12548, 11394, -7918, 4431, -2135, 916, -330,
    87, -14, 1], 364),
  ([-1, 17, -126, 541, -1503, 2839, -3688, 3178, -1479, -290, 1205, -1191, 736, -310, 86,
    -14, 1], 117),
  ([1, -19, 160, -792, 2569, -5739, 9003, -9913, 7545, -3908, 1491, -663, 441, -242, 80,
    -14, 1], 184),
  ([1, -19, 160, -792, 2572, -5775, 9188, -10460, 8580, -5207, 2566, -1222, 614, -271, 82,
    -14, 1], 65),
  ([-1, 21, -198, 1112, -4155, 10901, -20579, 28002, -26699, 16042, -3044, -4766, 5969,
    -3881, 1714, -540, 118, -16, 1], 340),
  ([0, 1], 246460)]

private def insidePieces : Pieces := [
  (256, [500, 8, 33, 66, 59, 67, 50, 50, 58, 58, 59, 58, 66]),
  (512, [337, 25, 114, 237, 215, 246, 178, 171, 206, 207, 216, 214, 229]),
  (768, [260, 44, 206, 443, 401, 465, 349, 327, 366, 368, 408, 403, 412]),
  (896, [227, 58, 277, 652, 566, 677, 520, 465, 522, 527, 584, 581, 570]),
  (960, [213, 66, 329, 803, 669, 816, 628, 552, 611, 620, 688, 707, 669]),
  (992, [206, 70, 352, 885, 731, 882, 687, 607, 652, 666, 744, 766, 730]),
  (1008, [203, 72, 364, 945, 758, 929, 731, 630, 674, 702, 765, 807, 757]),
  (1024, [201, 73, 372, 981, 777, 954, 755, 646, 689, 719, 777, 828, 775]),
  (1040, [188, 75, 380, 1032, 807, 980, 780, 663, 714, 737, 788, 848, 805]),
  (1056, [186, 76, 400, 1078, 827, 1019, 819, 680, 729, 755, 809, 868, 826]),
  (1072, [184, 77, 409, 1142, 847, 1047, 848, 709, 744, 774, 817, 888, 847]),
  (1088, [182, 79, 418, 1216, 868, 1077, 880, 728, 759, 805, 823, 917, 869]),
  (1120, [179, 81, 432, 1356, 912, 1136, 944, 758, 782, 837, 830, 942, 915]),
  (1136, [177, 83, 447, 1627, 947, 1188, 1018, 801, 816, 871, 832, 961, 953]),
  (1144, [175, 84, 455, 1961, 966, 1227, 1055, 817, 827, 889, 833, 968, 973]),
  (1152, [174, 85, 460, 2023, 978, 1247, 1081, 829, 834, 912, 832, 972, 987]),
  (1184, [172, 86, 473, 1545, 1022, 1310, 1167, 860, 852, 945, 830, 978, 1035]),
  (1216, [169, 100, 507, 1318, 1078, 1420, 1328, 925, 880, 1015, 824, 979, 1114]),
  (1232, [166, 102, 526, 1225, 1136, 1522, 1367, 971, 909, 1065, 818, 975, 1172]),
  (1248, [164, 104, 539, 1175, 1169, 1607, 1323, 1017, 920, 1113, 814, 970, 1227]),
  (1256, [163, 105, 549, 1150, 1207, 1675, 1266, 1045, 928, 1144, 811, 966, 1262]),
  (1264, [162, 105, 556, 1135, 1225, 1739, 1236, 1065, 932, 1166, 809, 963, 1286]),
  (1272, [162, 106, 563, 1122, 1244, 1813, 1208, 1086, 937, 1189, 806, 960, 1323]),
  (1280, [161, 107, 571, 1110, 1265, 1903, 1171, 1119, 941, 1224, 804, 957, 1348]),
  (1288, [160, 108, 578, 1088, 1285, 2020, 1147, 1143, 945, 1250, 802, 954, 1373]),
  (1296, [159, 108, 586, 1077, 1318, 2211, 1125, 1169, 948, 1277, 800, 952, 1407]),
  (1300, [159, 109, 603, 1070, 1335, 2522, 1110, 1200, 951, 1309, 788, 950, 1423]),
  (1301, [158, 109, 605, 1067, 1343, 2964, 1104, 1209, 951, 1318, 787, 949, 1429]),
  (1302, [158, 109, 606, 1066, 1346, 3187, 1102, 1213, 952, 1322, 787, 948, 1431]),
  (1304, [158, 109, 608, 1064, 1350, 2683, 1087, 1218, 952, 1328, 786, 948, 1434]),
  (1312, [158, 110, 613, 1059, 1366, 2316, 1076, 1238, 954, 1347, 785, 946, 1443]),
  (1320, [157, 111, 621, 1051, 1402, 2103, 1059, 1271, 957, 1378, 783, 944, 1451]),
  (1328, [156, 111, 630, 1043, 1429, 1978, 1044, 1319, 959, 1420, 781, 941, 1452]),
  (1336, [155, 112, 639, 1036, 1458, 1910, 1030, 1360, 961, 1449, 779, 939, 1446]),
  (1344, [155, 113, 648, 1030, 1500, 1849, 1016, 1418, 962, 1473, 778, 937, 1435]),
  (1352, [154, 114, 658, 1024, 1533, 1809, 1004, 1471, 964, 1488, 776, 935, 1419]),
  (1360, [153, 114, 668, 1018, 1569, 1767, 981, 1542, 965, 1504, 774, 933, 1402]),
  (1376, [152, 115, 684, 1010, 1639, 1730, 966, 1647, 966, 1478, 772, 931, 1363]),
  (1408, [150, 118, 729, 987, 1785, 1669, 938, 1611, 967, 1412, 768, 928, 1311]),
  (1472, [145, 122, 825, 969, 1769, 1623, 886, 1331, 967, 1267, 763, 926, 1220]),
  (1536, [140, 129, 1035, 960, 1579, 1620, 850, 1171, 964, 1160, 761, 937, 1144]),
  (1568, [136, 133, 1484, 962, 1531, 1648, 833, 1119, 964, 1118, 763, 957, 1115]),
  (1600, [133, 137, 1361, 968, 1518, 1679, 825, 1087, 965, 1088, 766, 977, 1103]),
  (1664, [129, 142, 1010, 982, 1521, 1756, 819, 1068, 971, 1070, 775, 1031, 1082]),
  (1696, [125, 147, 852, 1015, 1546, 1859, 819, 1064, 982, 1061, 787, 1109, 1081]),
  (1728, [123, 150, 779, 1035, 1574, 1947, 822, 1067, 1004, 1061, 808, 1175, 1085]),
  (1744, [121, 153, 741, 1053, 1611, 2023, 826, 1074, 1013, 1063, 818, 1255, 1102]),
  (1760, [120, 154, 718, 1066, 1630, 2069, 829, 1080, 1021, 1066, 825, 1324, 1107]),
  (1776, [119, 156, 687, 1081, 1649, 2125, 833, 1088, 1029, 1070, 832, 1401, 1114]),
  (1792, [118, 158, 667, 1108, 1665, 2166, 838, 1109, 1038, 1074, 841, 1456, 1121]),
  (1808, [117, 160, 650, 1125, 1677, 2207, 843, 1121, 1048, 1080, 850, 1449, 1131]),
  (1824, [115, 161, 633, 1143, 1681, 2220, 849, 1134, 1059, 1087, 859, 1372, 1141]),
  (1856, [114, 164, 610, 1170, 1666, 2188, 860, 1159, 1077, 1111, 876, 1247, 1160]),
  (1888, [112, 168, 572, 1215, 1616, 2088, 877, 1215, 1114, 1133, 912, 1118, 1203]),
  (1920, [109, 172, 547, 1233, 1542, 1960, 909, 1279, 1143, 1162, 943, 1018, 1246]),
  (1952, [107, 175, 525, 1220, 1469, 1835, 936, 1384, 1170, 1211, 980, 936, 1318]),
  (1968, [106, 178, 509, 1180, 1426, 1744, 959, 1510, 1184, 1249, 1025, 880, 1381]),
  (1984, [105, 180, 488, 1155, 1388, 1684, 978, 1587, 1189, 1279, 1051, 852, 1449]),
  (2000, [104, 182, 479, 1128, 1362, 1638, 1009, 1622, 1188, 1327, 1081, 827, 1537]),
  (2016, [103, 184, 470, 1101, 1338, 1584, 1032, 1542, 1182, 1373, 1126, 803, 1665]),
  (2032, [102, 186, 461, 1063, 1314, 1542, 1059, 1441, 1169, 1443, 1165, 770, 1916]),
  (2040, [101, 188, 454, 1043, 1287, 1513, 1081, 1370, 1157, 1512, 1210, 754, 2064]),
  (2048, [100, 189, 450, 1031, 1276, 1483, 1109, 1334, 1147, 1560, 1235, 744, 1869]),
  (2056, [89, 201, 446, 1018, 1265, 1465, 1126, 1301, 1137, 1633, 1262, 734, 1732]),
  (2064, [88, 202, 442, 1006, 1255, 1447, 1145, 1260, 1126, 1727, 1301, 724, 1633]),
  (2072, [88, 203, 438, 983, 1244, 1429, 1166, 1233, 1115, 1864, 1330, 714, 1554]),
  (2076, [87, 203, 435, 974, 1237, 1417, 1183, 1214, 1106, 2053, 1352, 707, 1512]),
  (2080, [87, 204, 433, 968, 1232, 1408, 1205, 1202, 1100, 2306, 1366, 703, 1477]),
  (2084, [87, 204, 431, 962, 1227, 1389, 1218, 1179, 1084, 2318, 1378, 687, 1454]),
  (2088, [87, 205, 429, 957, 1222, 1381, 1230, 1167, 1078, 2057, 1400, 683, 1432]),
  (2096, [86, 206, 427, 948, 1215, 1369, 1250, 1151, 1069, 1860, 1412, 676, 1403]),
  (2104, [86, 207, 423, 937, 1205, 1353, 1279, 1130, 1057, 1716, 1416, 668, 1357]),
  (2112, [85, 208, 419, 927, 1185, 1337, 1320, 1111, 1045, 1617, 1406, 659, 1326]),
  (2128, [85, 209, 414, 911, 1171, 1315, 1365, 1072, 1027, 1510, 1358, 647, 1273]),
  (2144, [84, 211, 407, 880, 1153, 1275, 1418, 1039, 1004, 1408, 1284, 631, 1225]),
  (2160, [83, 213, 389, 861, 1136, 1247, 1406, 1009, 970, 1328, 1222, 616, 1172]),
  (2176, [82, 216, 382, 843, 1119, 1221, 1336, 970, 948, 1261, 1156, 601, 1135]),
  (2192, [81, 218, 376, 826, 1102, 1184, 1257, 944, 927, 1213, 1109, 576, 1101]),
  (2208, [80, 220, 370, 809, 1075, 1160, 1184, 919, 907, 1161, 1056, 562, 1060]),
  (2240, [78, 223, 360, 775, 1051, 1125, 1106, 875, 868, 1108, 1001, 542, 1019]),
  (2304, [76, 230, 343, 731, 1006, 1049, 967, 816, 815, 1010, 903, 505, 937]),
  (2432, [70, 244, 312, 645, 909, 926, 801, 709, 715, 861, 756, 428, 815]),
  (2560, [64, 263, 264, 552, 784, 780, 644, 587, 607, 727, 627, 342, 681]),
  (3072, [48, 332, 181, 376, 545, 529, 415, 401, 410, 486, 414, 174, 460]),
  (3584, [27, 474, 87, 185, 264, 255, 200, 187, 202, 247, 202, -15, 229]),
  (4096, [8, 800, 25, 51, 69, 68, 51, 51, 51, 67, 51, -149, 60])]


private def outsidePieces : Pieces := [
  (1048, [0, 75, 446, 970, 1730, 1721, 1143, 1141, 1139, 1119, 1354, 1262, 1365, 188]),
  (1072, [0, 77, 461, 1021, 1662, 1423, 1031, 1187, 1211, 1063, 1543, 1376, 1302, 185]),
  (1084, [0, 78, 472, 1054, 1686, 1316, 985, 1228, 1264, 1045, 1822, 1503, 1270, 182]),
  (1096, [0, 80, 480, 1077, 1735, 1258, 969, 1246, 1315, 1038, 2014, 1610, 1262, 181]),
  (1102, [0, 80, 486, 1106, 1775, 1229, 959, 1256, 1347, 1035, 1806, 1718, 1258, 180]),
  (1108, [0, 81, 501, 1119, 1821, 1212, 954, 1262, 1370, 1033, 1703, 1810, 1256, 179]),
  (1114, [0, 81, 505, 1132, 1862, 1185, 950, 1267, 1405, 1032, 1624, 1910, 1255, 179]),
  (1120, [0, 82, 509, 1145, 1922, 1170, 946, 1270, 1431, 1031, 1559, 1955, 1254, 178]),
  (1132, [0, 83, 515, 1166, 2012, 1149, 941, 1273, 1473, 1030, 1486, 1849, 1254, 177]),
  (1144, [0, 84, 523, 1206, 2022, 1125, 935, 1274, 1545, 1031, 1422, 1685, 1254, 176]),
  (1150, [0, 84, 530, 1229, 1923, 1109, 932, 1271, 1605, 1032, 1374, 1610, 1256, 174]),
  (1156, [0, 85, 534, 1245, 1851, 1088, 931, 1269, 1637, 1034, 1352, 1560, 1257, 174]),
  (1162, [0, 85, 539, 1262, 1785, 1079, 930, 1265, 1665, 1035, 1333, 1526, 1259, 173]),
  (1168, [0, 86, 543, 1280, 1736, 1070, 929, 1262, 1685, 1037, 1315, 1486, 1261, 172]),
  (1180, [0, 87, 550, 1319, 1664, 1057, 928, 1255, 1705, 1041, 1281, 1449, 1264, 172]),
  (1192, [0, 88, 559, 1360, 1586, 1042, 927, 1245, 1666, 1046, 1253, 1409, 1269, 170]),
  (1216, [0, 100, 574, 1442, 1506, 1021, 928, 1230, 1581, 1056, 1220, 1351, 1277, 168]),
  (1240, [0, 103, 605, 1567, 1415, 986, 931, 1209, 1484, 1073, 1173, 1305, 1301, 166]),
  (1264, [0, 105, 627, 1702, 1341, 966, 937, 1179, 1421, 1104, 1145, 1260, 1316, 163]),
  (1288, [0, 107, 650, 1677, 1279, 949, 944, 1162, 1364, 1128, 1122, 1235, 1331, 161]),
  (1312, [0, 109, 674, 1570, 1236, 933, 954, 1148, 1330, 1156, 1105, 1216, 1345, 158]),
  (1324, [0, 111, 705, 1509, 1208, 923, 962, 1139, 1310, 1179, 1082, 1206, 1356, 157]),
  (1336, [0, 112, 719, 1464, 1180, 917, 968, 1134, 1288, 1206, 1076, 1189, 1362, 155]),
  (1348, [0, 113, 734, 1435, 1164, 911, 974, 1129, 1278, 1223, 1070, 1184, 1369, 154]),
  (1360, [0, 114, 749, 1411, 1149, 905, 980, 1125, 1269, 1240, 1065, 1180, 1374, 153]),
  (1372, [0, 115, 766, 1378, 1135, 889, 987, 1121, 1261, 1257, 1060, 1177, 1379, 152]),
  (1384, [0, 116, 783, 1360, 1122, 884, 1005, 1117, 1255, 1273, 1056, 1175, 1383, 151]),
  (1408, [0, 118, 821, 1336, 1104, 877, 1016, 1113, 1247, 1305, 1051, 1173, 1388, 149]),
  (1456, [0, 121, 887, 1301, 1061, 864, 1040, 1107, 1237, 1317, 1044, 1174, 1404, 146]),
  (1504, [0, 126, 1028, 1262, 1025, 850, 1070, 1105, 1232, 1255, 1039, 1185, 1403, 142]),
  (1552, [0, 131, 1270, 1247, 984, 838, 1103, 1106, 1236, 1165, 1040, 1218, 1385, 138]),
  (1564, [0, 134, 1770, 1244, 967, 831, 1109, 1109, 1242, 1119, 1043, 1239, 1380, 135]),
  (1576, [0, 135, 1827, 1244, 961, 828, 1110, 1110, 1246, 1102, 1045, 1249, 1378, 134]),
  (1600, [0, 137, 1411, 1245, 953, 825, 1107, 1113, 1252, 1066, 1048, 1266, 1375, 133]),
  (1648, [0, 141, 1142, 1252, 937, 818, 1083, 1119, 1267, 1022, 1056, 1321, 1371, 130]),
  (1696, [0, 146, 971, 1269, 918, 809, 1051, 1127, 1306, 961, 1071, 1419, 1370, 126]),
  (1744, [0, 151, 869, 1309, 902, 801, 1012, 1135, 1340, 918, 1103, 1576, 1372, 122]),
  (1768, [0, 155, 818, 1341, 879, 785, 971, 1140, 1368, 878, 1122, 1707, 1376, 120]),
  (1780, [0, 157, 785, 1361, 874, 782, 956, 1141, 1383, 865, 1132, 1658, 1379, 118]),
  (1792, [0, 158, 771, 1376, 871, 780, 946, 1142, 1402, 856, 1140, 1606, 1382, 118]),
  (1804, [0, 159, 758, 1404, 868, 778, 937, 1142, 1410, 848, 1148, 1540, 1384, 117]),
  (1816, [0, 161, 746, 1423, 864, 776, 927, 1141, 1417, 840, 1157, 1479, 1386, 116]),
  (1840, [0, 163, 729, 1457, 860, 774, 913, 1140, 1424, 829, 1171, 1412, 1401, 115]),
  (1888, [0, 167, 687, 1560, 851, 768, 876, 1134, 1422, 807, 1214, 1285, 1408, 112]),
  (1936, [0, 173, 651, 1849, 839, 761, 843, 1119, 1375, 769, 1263, 1170, 1411, 109]),
  (1960, [0, 177, 627, 1937, 831, 755, 820, 1104, 1332, 751, 1316, 1108, 1406, 106]),
  (1984, [0, 180, 613, 1689, 826, 751, 806, 1080, 1300, 739, 1342, 1061, 1386, 105]),
  (2032, [0, 184, 581, 1503, 818, 745, 774, 1059, 1242, 722, 1368, 1012, 1365, 103]),
  (2056, [0, 189, 562, 1371, 811, 739, 755, 1037, 1186, 707, 1363, 957, 1335, 100]),
  (2068, [0, 202, 553, 1327, 807, 736, 745, 1025, 1165, 688, 1348, 937, 1318, 88]),
  (2080, [0, 203, 548, 1301, 804, 734, 739, 1017, 1151, 683, 1333, 924, 1306, 87]),
  (2092, [0, 205, 542, 1266, 802, 731, 733, 1009, 1138, 678, 1317, 911, 1283, 87]),
  (2104, [0, 206, 536, 1243, 788, 729, 727, 1001, 1125, 673, 1288, 888, 1271, 86]),
  (2128, [0, 209, 528, 1212, 784, 726, 719, 979, 1105, 666, 1260, 870, 1251, 85]),
  (2176, [0, 213, 513, 1145, 777, 719, 702, 955, 1059, 652, 1204, 837, 1213, 83]),
  (2272, [0, 223, 473, 1043, 760, 704, 659, 908, 983, 625, 1082, 765, 1127, 78]),
  (2368, [0, 237, 438, 936, 737, 671, 620, 837, 907, 581, 964, 682, 1025, 73]),
  (2560, [0, 258, 381, 810, 685, 633, 556, 744, 788, 533, 829, 576, 885, 65]),
  (2944, [0, 319, 302, 611, 574, 533, 446, 577, 613, 432, 622, 404, 672, 51]),
  (3328, [0, 417, 200, 402, 404, 373, 311, 385, 407, 304, 408, 201, 442, 34]),
  (3712, [0, 559, 111, 222, 225, 219, 170, 221, 224, 167, 224, 22, 244, 19]),
  (4096, [0, 874, 31, 62, 63, 62, 50, 62, 63, 50, 63, -138, 69, 6])]


-- Each entry gives an integer polynomial in w and a weight numerator (denominator 2 ^ 20).
private def original : Factors := [
  ([0, 1], 253410),
  ([-1, 1], 199486),
  ([1, -3, 4, -2, 1], 7862),
  ([1, -6, 17, -27, 26, -16, 8, -3, 1], 2577),
  ([1, -6, 16, -22, 14, 0, -3, -1, 1, 1], 338),
  ([-1, 7, -22, 37, -31, 3, 15, -8, -2, 1], 555),
  ([1, -5, 11, -11, 3, 3, -2, 1], 646),
  ([1, -5, 11, -12, 7, -4, 5, -3, 1], 168),
  ([1, -5, 12, -16, 13, -7, 4, -2, 1], 364),
  ([-1, 7, -21, 34, -30, 13, -2, 0, 1], 117),
  ([1, -5, 12, -15, 9, -1, 0, -1, 1], 184),
  ([1, -5, 12, -15, 10, -3, 2, -1, 1], 65),
  ([1, -6, 17, -28, 30, -22, 11, -2, -1, 1], 340)]

private lemma sq_table (t : ℝ) : List.Forall₂
    (fun e f => e.2 = f.2 ∧ sqTerm t e.1 = hor t f.1) original insideSq := by
  unfold original insideSq
  repeat' refine List.Forall₂.cons ⟨rfl, ?_⟩ ?_
  all_goals first
    | exact .nil
    | simp only [sqTerm, splitVal, hor, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
-- Kernel reduction checks all rational tangents and affine polynomial substitutions.
private theorem inside_ok : check insideSq 0 insidePieces := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
-- Kernel reduction checks all rational tangents and affine polynomial substitutions.
private theorem outside_ok : check outsideSq 1024 outsidePieces := by decide +kernel


private lemma unit_log_bound {z : ℂ} (hz : ‖z‖ = 1)
    (hn : evalFactors (z * (1 - z)) original ≠ 0) :
    Real.log (‖evalFactors (z * (1 - z)) original‖ ^ 2) ≤
      (denom : ℝ) * (-0.49649 + Real.log (max 1 (‖1 - z‖ ^ 2))) := by
  let t := ‖1 - z‖ ^ 2
  obtain ⟨hpos, hlog⟩ := log_of_nonzero original (w := z * (1 - z)) (by decide) hn
  obtain ⟨hq, hle⟩ := logs_correspond z hz original insideSq (sq_table t) hpos
  rw [hlog, hle]
  change logs t insideSq ≤ (denom : ℝ) * (-0.49649 + Real.log (max 1 t))
  have ht : 0 ≤ t := sq_nonneg _
  by_cases h : t ≤ 1
  · rw [max_eq_left h, Real.log_one, add_zero]
    have H := check_spec insideSq 0 insidePieces inside_ok t hq
      (by norm_num [grid]; linarith) (by dsimp [grid]; push_cast; linarith)
    linarith
  · have ht1 := lt_of_not_ge h
    have ht0 : 0 < t := by linarith
    rw [max_eq_right ht1.le]
    have hnorm := norm_sub_le (1 : ℂ) z
    rw [norm_one, hz] at hnorm
    have ht4 : t ≤ 4 := by dsimp [t]; nlinarith [norm_nonneg (1 - z)]
    obtain ⟨hp, hr⟩ := reverse_logs insideSq ht0 hq
    have hlow : 1 / 4 ≤ t⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le ht0 ht4
    have hhigh : t⁻¹ ≤ 1 := (inv_le_one₀ ht0).mpr ht1.le
    have he : outsideSq = revF insideSq ++ [([0, 1], denom - degSum insideSq)] := by decide +kernel
    have hout : ∀ e ∈ outsideSq, 0 < hor t⁻¹ e.1 := by
      rw [he]; intro e hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hp e hmem
      · obtain rfl := List.mem_singleton.mp hmem
        simpa [hor] using inv_pos.mpr ht0
    have H := check_spec outsideSq 1024 outsidePieces outside_ok t⁻¹ hout
      (by norm_num; linarith) (by norm_num; linarith)
    rw [he, logs_append] at H
    simp only [logs, hor, Int.cast_zero, Int.cast_one, mul_zero, add_zero,
      mul_one, zero_add, Real.log_inv] at H
    have hd : degSum insideSq = 802116 := by decide
    rw [hr, hd]; rw [hd] at H
    norm_num [denom] at H ⊢
    linarith only [H]

private lemma unit_bound
    {z : ℂ} (hz : ‖z‖ = 1) : ‖evalFactors (z * (1 - z)) original‖ ≤
    Real.exp (-0.248245) ^ denom * (max 1 ‖z‖ * max 1 ‖1 - z‖) ^ denom := by
  by_cases h : evalFactors (z * (1 - z)) original = 0
  · rw [h, norm_zero]; positivity
  have H := unit_log_bound hz h
  have hm : max 1 (‖1 - z‖ ^ 2) = (max 1 ‖1 - z‖) ^ 2 := by
    by_cases h' : ‖1 - z‖ ≤ 1
    · simp [max_eq_left h', max_eq_left (pow_le_one₀ (norm_nonneg _) h')]
    · have hh := le_of_not_ge h'; simp [max_eq_right hh, max_eq_right (one_le_pow₀ hh)]
  rw [hm, Real.log_pow, Real.log_pow] at H
  rw [hz, max_self, one_mul, ← Real.log_le_log_iff (norm_pos_iff.mpr h) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_pow]
  linarith
open Complex Polynomial Set Filter Bornology

private def sides (out : Bool) (g : ℂ → ℂ) : Set ℂ :=
  if out then {z | 1 < ‖g z‖} else {z | ‖g z‖ < 1}

private lemma sides_front {g : ℂ → ℂ} (hg : Continuous g) (b : Bool) :
    frontier (sides b g) ⊆ {z | ‖g z‖ = 1} := by
  cases b
  · exact frontier_lt_subset_eq hg.norm continuous_const
  · exact fun z hz => (frontier_lt_subset_eq continuous_const hg.norm hz).symm

private lemma sides_cl {g : ℂ → ℂ} (hg : Continuous g) (b : Bool) {z : ℂ}
    (hz : z ∈ closure (sides b g)) :
    max 1 ‖g z‖ = ‖(if b then g z else 1 : ℂ)‖ := by
  cases b
  · simpa only [Bool.false_eq_true, ite_false, norm_one] using
      max_eq_left (closure_lt_subset_le hg.norm continuous_const hz)
  · exact max_eq_right (closure_lt_subset_le continuous_const hg.norm hz)

-- Within each region the two maxima are norms of fixed holomorphic factors.
private lemma bound_on_cell (p : ℂ[X]) (N : ℕ) (a : ℝ) (R : ℝ) (b d : Bool) (z : ℂ)
    (hR : ‖z‖ < R) (hz : z ∈ sides b id ∩ sides d (1 - ·))
    (hbound : ∀ w : ℂ, ‖w‖ = 1 ∨ ‖1 - w‖ = 1 ∨ ‖w‖ = R →
      ‖p.eval w‖ ≤ a * (max 1 ‖w‖ * max 1 ‖1 - w‖) ^ N) :
    ‖p.eval z‖ ≤ a * (max 1 ‖z‖ * max 1 ‖1 - z‖) ^ N := by
  let U := (sides b id ∩ sides d (1 - ·)) ∩ Metric.ball (0 : ℂ) R
  let D (w : ℂ) := ((if b then w else 1) * (if d then 1 - w else 1)) ^ N
  have hc : Continuous (fun w : ℂ => 1 - w) := continuous_const.sub continuous_id
  have hDc (w : ℂ) (hw : w ∈ closure U) :
      ‖D w‖ = (max 1 ‖w‖ * max 1 ‖1 - w‖) ^ N := by
    have h1 := closure_mono (s := U) (t := sides b id) (fun _ h => h.1.1) hw
    have h2 := closure_mono (s := U) (t := sides d (fun w => 1 - w)) (fun _ h => h.1.2) hw
    simp only [D, norm_pow, norm_mul]
    rw [show max 1 ‖w‖ = ‖(if b then w else 1 : ℂ)‖ from sides_cl continuous_id b h1,
      show max 1 ‖1 - w‖ = ‖(if d then 1 - w else 1 : ℂ)‖ from sides_cl hc d h2]
  have h0 (w : ℂ) (hw : w ∈ closure U) : D w ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hDc w hw]
    positivity
  have hbnd : IsBounded U := Metric.isBounded_ball.subset inter_subset_right
  have hdD : Differentiable ℂ D := by cases b <;> cases d <;> dsimp [D] <;> fun_prop
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w => p.eval w / D w) hbnd
    ((p.differentiable.differentiableOn.div hdD.differentiableOn h0).diffContOnCl) (C := a) (by
      intro w hw
      have hcl := frontier_subset_closure hw
      have hfb : ‖w‖ = 1 ∨ ‖1 - w‖ = 1 ∨ ‖w‖ = R := by
        rcases frontier_inter_subset _ _ hw with h | h
        · rcases frontier_inter_subset _ _ h.1 with h | h
          · exact Or.inl (sides_front continuous_id b h.1)
          · exact Or.inr (Or.inl (sides_front hc d h.2))
        · exact Or.inr (Or.inr (by simpa [Metric.mem_sphere, dist_zero_right] using
            (Metric.frontier_ball_subset_sphere h.2)))
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (h0 w hcl)), hDc w hcl]
      exact hbound w hfb) (z := z) (subset_closure (show z ∈ U from
        ⟨hz, by simpa [Metric.mem_ball] using hR⟩))
  have hcl := subset_closure (show z ∈ U from ⟨hz, by simpa [Metric.mem_ball] using hR⟩)
  rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr (h0 z hcl)), hDc z hcl] at hh

private lemma circle_to_plane (p : ℂ[X]) (N : ℕ) (a : ℝ) (ha : 0 < a)
    (hdeg : p.degree < ((X * (1 - X) : ℂ[X]) ^ N).degree)
    (hc : ∀ w : ℂ, ‖w‖ = 1 ∨ ‖1 - w‖ = 1 →
      ‖p.eval w‖ ≤ a * (max 1 ‖w‖ * max 1 ‖1 - w‖) ^ N) (z : ℂ) :
    ‖p.eval z‖ ≤ a * (max 1 ‖z‖ * max 1 ‖1 - z‖) ^ N := by
  by_cases hz : ‖z‖ = 1 ∨ ‖1 - z‖ = 1
  · exact hc z hz
  have he := (Polynomial.isLittleO_cobounded_of_degree_lt hdeg).bound ha
  obtain ⟨r, _, hr⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp he
  let R := max r (‖z‖+1)
  have hR : ‖z‖ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  apply bound_on_cell p N a R (decide (1 < ‖z‖)) (decide (1 < ‖1 - z‖)) z hR
  · simp only [sides, decide_eq_true_eq, mem_inter_iff, id_eq]
    constructor <;> split <;> simp_all <;> grind
  · intro w hw
    rcases hw with h | h | h
    · exact hc w (Or.inl h)
    · exact hc w (Or.inr h)
    have H := hr (x := w) (show r ≤ ‖w‖ from h ▸ le_max_left _ _)
    simp only [eval_pow, eval_mul, eval_sub, eval_one, eval_X, norm_pow, norm_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)) N) ha.le)
open Polynomial NumberField IntermediateField Module

-- The norm of a nonzero algebraic integer is a nonzero integer.
private lemma integer_log_sum_nonneg {K : Type*} [Field K] [NumberField K]
    (y : 𝓞 K) (hy : y ≠ 0) : 0 ≤ ∑ v : InfinitePlace K, v.mult * Real.log (v (y : K)) := by
  have hy' : (y : K) ≠ 0 := fun h => hy (Subtype.ext h)
  have h : (1 : ℝ) ≤ |(Algebra.norm ℚ (y : K) : ℝ)| := by
    rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hy)
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm] at h
  have hlog := Real.log_nonneg h
  rw [Real.log_prod (fun v _ => pow_ne_zero _ ((v.val.pos hy').ne'))] at hlog
  simpa only [Real.log_pow] using hlog

private lemma arch_log_le_height {K : Type*} [Field K] [NumberField K] (x : K) :
    (∑ v : InfinitePlace K, v.mult * Real.log (max 1 (v x))) ≤ _root_.Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  simp_rw [Real.posLog_eq_log_max_one (apply_nonneg _ _)]
  exact le_add_of_nonneg_right (finsum_nonneg (fun v => Real.log_nonneg (le_max_left _ _)))

private lemma aux_height_bound {K : Type*} [Field K] [NumberField K]
    (x : 𝓞 K) (p : ℤ[X]) (hp : aeval (x : K) p ≠ 0) (N : ℕ) (hN : 0 < N) (c : ℝ)
    (harch : ∀ z : ℂ, ‖aeval z p‖ ≤
      (Real.exp (-c) * (max 1 ‖z‖ * max 1 ‖1 - z‖)) ^ N) :
    (Module.finrank ℚ K : ℝ) * c ≤
      _root_.Height.logHeight₁ (x : K) + _root_.Height.logHeight₁ (1 - (x : K)) := by
  have hy : ((aeval x p : 𝓞 K) : K) = aeval (x : K) p := by
    exact (aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 K) K) x p).symm
  have hsum := integer_log_sum_nonneg (aeval x p) (fun h => hp (hy ▸ congrArg Subtype.val h))
  rw [hy] at hsum
  have hv (v : InfinitePlace K) : Real.log (v (aeval (x : K) p)) ≤
      N * (-c + (Real.log (max 1 (v (x : K))) + Real.log (max 1 (v (1 - (x : K)))))) := by
    have hh := harch (v.embedding (x : K))
    have heval : v.embedding (aeval (x : K) p) = aeval (v.embedding (x : K)) p :=
      (aeval_algHom_apply v.embedding.toIntAlgHom (x : K) p).symm
    rw [← heval, ← map_one v.embedding, ← map_sub, InfinitePlace.norm_embedding_eq,
      InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq] at hh
    have h := Real.log_le_log (v.val.pos hp) hh
    rwa [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity)] at h
  have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hv v) (Nat.cast_nonneg v.mult)
  simp_rw [mul_left_comm (↑(InfinitePlace.mult _) : ℝ) (N : ℝ), ← Finset.mul_sum] at h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos := nonneg_of_mul_nonneg_right (hsum.trans h) hN'
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at hpos
  linarith only [hpos, arch_log_le_height (x : K), arch_log_le_height (1 - (x : K))]

private lemma transfer_finite (p : ℤ[X]) (hp : p ≠ 0) (N : ℕ) (hN : 0 < N) (c : ℝ)
    (harch : ∀ z : ℂ, ‖aeval z p‖ ≤ (Real.exp (-c) * (max 1 ‖z‖ * max 1 ‖1 - z‖)) ^ N)
    {H : ℝ} (hH : H < c) :
    (zhangZagierSublevelSet H ∩ {α : AlgebraicClosure ℚ | IsIntegral ℤ α}).Finite := by
  apply (p.rootSet_finite (AlgebraicClosure ℚ)).subset
  rintro α ⟨hHα, hint⟩
  apply (mem_rootSet_of_ne hp).mpr
  by_contra hn
  let L := IntermediateField.adjoin ℚ {α}
  let fin : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral α)
  let nf : NumberField L := {}
  let x : L := IntermediateField.AdjoinSimple.gen ℚ α
  have hx : IsIntegral ℤ x :=
    (isIntegral_algHom_iff (L.val.restrictScalars ℤ) Subtype.val_injective).mp hint
  let y : 𝓞 L := ⟨x, hx⟩
  have hmap : aeval (y : L) p ≠ 0 := by
    intro he
    exact hn ((aeval_algHom_apply L.val.toRingHom.toIntAlgHom (y : L) p).trans
      ((congrArg L.val.toRingHom he).trans (map_zero _)))
  have hm := aux_height_bound y p hmap N hN c harch
  have h0 := absLogHeight_eq_normalized_logHeight L (y : L)
  have h1 := absLogHeight_eq_normalized_logHeight L (1 - (y : L))
  change absLogHeight₁ α = _ at h0
  change absLogHeight₁ (1 - α) = _ at h1
  change zhangZagierHeight α ≤ H at hHα
  rw [zhangZagierHeight, h0, h1, ← add_div] at hHα
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  exact hH.not_ge ((le_div_iff₀ hd).mpr (by simpa [mul_comm] using hm) |>.trans hHα)

private noncomputable def auxPoly (R : Type*) [CommRing R] : Polynomial R :=
  evalFactors (X * (1 - X)) original

private lemma aux_aeval {R : Type*} [CommRing R] (x : R) :
    aeval x (auxPoly ℤ) = evalFactors (x * (1 - x)) original := by
  have hh := map_factors (aeval (R := ℤ) x).toRingHom (X * (1 - X)) original
  change aeval x (auxPoly ℤ) = evalFactors (aeval x (X * (1 - X) : ℤ[X])) original at hh
  simpa only [map_mul, map_sub, map_one, aeval_X] using hh

private lemma aux_eval (z : ℂ) : (auxPoly ℂ).eval z = evalFactors (z * (1 - z)) original := by
  have hh := map_factors (evalRingHom z) (X * (1 - X)) original
  rw [Polynomial.coe_evalRingHom] at hh
  exact hh.trans (congrArg (fun w : ℂ => evalFactors w original)
    (show (X * (1 - X) : ℂ[X]).eval z = _ by simp))

private lemma aux_ne : auxPoly ℤ ≠ 0 := by
  have h : ∀ e ∈ original, hor (-2 : ℤ) e.1 ≠ 0 := by decide
  have hprod (ds : Factors) (hn : ∀ e ∈ ds, hor (-2 : ℤ) e.1 ≠ 0) :
      evalFactors (-2 : ℤ) ds ≠ 0 := by
    induction ds with
    | nil => exact one_ne_zero
    | cons e es ih =>
      rcases e with ⟨p, n⟩
      exact mul_ne_zero (pow_ne_zero _ (hn (p, n) (by simp))) (ih (fun e he => hn e (by simp [he])))
  intro he
  have h0 := aux_aeval (-1 : ℤ)
  rw [he, map_zero, show (-1 : ℤ) * (1 - -1) = -2 by decide] at h0
  exact hprod original h h0.symm

private def upperDeg : Factors → ℕ
  | [] => 0
  | (p, n) :: ps => 2 * p.length * n + upperDeg ps

private lemma aux_deg : (auxPoly ℂ).degree < ((X * (1 - X) : ℂ[X]) ^ denom).degree := by
  let w : ℂ[X] := X * (1 - X)
  have hw : w.natDegree ≤ 2 := by dsimp [w]; compute_degree
  have hq (q : List ℤ) : (hor w q).natDegree ≤ 2 * q.length := by
    induction q with
    | nil => simp [hor]
    | cons a p ih =>
      simp only [hor, List.length_cons]
      refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
      · simp
      · omega
  have hg (ds : Factors) : (evalFactors w ds).natDegree ≤ upperDeg ds := by
    induction ds with
    | nil => simp [evalFactors, upperDeg]
    | cons e ds ih =>
      obtain ⟨p, n⟩ := e
      change ((hor w p) ^ n * evalFactors w ds).natDegree ≤ 2 * p.length * n + upperDeg ds
      exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le.trans
        (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right n (hq p))) ih)
  have hW : w.natDegree = 2 := by dsimp [w]; compute_degree!
  have hW0 : w ≠ 0 := fun he => by simp [he] at hW
  have hdeg : (auxPoly ℂ).degree ≤ ↑(upperDeg original) :=
    degree_le_of_natDegree_le (hg original)
  change (auxPoly ℂ).degree < (w ^ denom).degree
  rw [degree_eq_natDegree (pow_ne_zero _ hW0), natDegree_pow, hW]
  exact hdeg.trans_lt (Nat.cast_lt.mpr (by decide))

private lemma aux_global
    (z : ℂ) : ‖aeval z (auxPoly ℤ)‖ ≤
      (Real.exp (-0.248245) * (max 1 ‖z‖ * max 1 ‖1 - z‖)) ^ denom := by
  rw [aux_aeval, ← aux_eval, mul_pow]
  apply circle_to_plane _ _ _ (by positivity) aux_deg _ z
  intro w hw
  rw [aux_eval]
  rcases hw with h | h
  · exact unit_bound h
  · simpa only [sub_sub_cancel, mul_comm (1 - w) w, mul_comm (max 1 ‖1 - w‖) (max 1 ‖w‖)] using
      unit_bound h


/-- **Doche's lower bound for the Zhang–Zagier essential minimum.** For every real
$H < 0.24824$, only finitely many algebraic integers $\alpha$ satisfy
$h(\alpha) + h(1 - \alpha) \le H$, where $h$ is the absolute logarithmic Weil height.
Equivalently, $0.24824$ is at most the essential minimum of the Zhang–Zagier height
$h(\alpha) + h(1 - \alpha)$ on the algebraic integers: the supremum of the reals $H$ for which
only finitely many algebraic integers $\alpha$ have $h(\alpha) + h(1 - \alpha) \le H$. Decimals
denote exact rational numbers.

Source: Christophe Doche, “On the spectrum of the Zhang-Zagier height,” Math. Comp. 70
(2001), no. 233, 419–430, as reported by Valérie Flammang, “On the Zhang-Zagier measure,”
Int. J. Number Theory 14 (2018), no. 10, 2663–2671, Section 1 (the paragraph before
Theorem 1), which states Doche's bound for algebraic integers; also recorded in
teorth/optimizationproblems, `constants/82a.md`.
-/
public theorem doche2001_le_zhangZagierEssentialMinimum :
    ∀ H : ℝ, H < 0.24824 →
      (zhangZagierSublevelSet H ∩ {α : AlgebraicClosure ℚ | IsIntegral ℤ α}).Finite := by
  intro H hH
  apply transfer_finite (auxPoly ℤ) aux_ne denom (by decide) 0.248245 aux_global
  exact hH.trans (by norm_num)

end MathlibExt.NumberTheory.Height
