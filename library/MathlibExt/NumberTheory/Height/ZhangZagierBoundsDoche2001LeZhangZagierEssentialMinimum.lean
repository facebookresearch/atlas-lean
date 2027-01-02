/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.ZhangZagier
import MathlibExt.NumberTheory.Height.ZhangZagier.Flammang
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Polynomial.Basic

/-!
# Doche's and Flammang's lower bounds for integral Zhang–Zagier heights

For every real `H < 0.24874`, only finitely many algebraic integers have Zhang–Zagier height
at most `H`. A single auxiliary polynomial gives both bounds. We check the logarithmic
majorants on two arcs of the unit circle, extend the estimate to the plane by the maximum
principle, and use the integral norm outside the roots of the polynomial.

## References

* [C. Doche, *On the spectrum of the Zhang-Zagier height*
  (pp. 419–430)][doche2001spectrum] (not read; unverified).
* [V. Flammang, *On the Zhang–Zagier measure*
  (§1, before Theorem 1, and Theorem 1)][flammang2018measure] (not read; unverified).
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

-- The certificate uses nonnegative codes, so only the lower estimates on the two logarithms
-- enter the tangent bound. Integer division rounds the slope upwards.
open ZhangZagier.Flammang

private lemma slope_le (c : ℕ) :
    (281474976710656 : ℝ) * (2 ^ (c / 100) * (129 / 128 : ℝ) ^ (c % 100)) ≤ slope c := by
  let j := c % 100
  let u := (281474976710656 <<< (c / 100)) * 129 ^ j
  let v := 128 ^ j
  have hv : 0 < v := by dsimp [v]; positivity
  have hu : u ≤ v * slope c := by
    have h := Nat.div_add_mod (u + (v - 1)) v
    have hm := Nat.mod_lt (u + (v - 1)) hv
    change u ≤ v * ((u + (v - 1)) / v)
    omega
  have h : (u : ℝ) ≤ (v : ℝ) * slope c := by exact_mod_cast hu
  dsimp [u, v, j] at h
  rw [Nat.shiftLeft_eq] at h
  push_cast at h
  rw [div_pow]
  field_simp
  linarith only [h]

private lemma line_bound (c : ℕ) {y : ℝ} (hy : 0 < y) :
    1000000000 * 281474976710656 * Real.log y ≤
      1000000000 * slope c * y - 281474976710656 * bias c := by
  have e := Real.log_le_sub_one_of_pos
    (show 0 < (2 : ℝ) ^ (c / 100) * (129 / 128) ^ (c % 100) * y by positivity)
  rw [Real.log_mul (by positivity) hy.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at e
  have hj : 7782140 / 1000000000 < Real.log (129 / 128) := by
    have h := Real.sum_range_le_log_div (x := 1 / 257) (by norm_num) (by norm_num) 2
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  have hj' := mul_le_mul_of_nonneg_left hj.le (Nat.cast_nonneg (c % 100) : (0 : ℝ) ≤ _)
  have hk := mul_le_mul_of_nonneg_left
    (show 693147180 / 1000000000 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (c / 100) : (0 : ℝ) ≤ _)
  have hy' := mul_le_mul_of_nonneg_right (slope_le c) hy.le
  unfold bias
  push_cast
  linarith only [e, hy', hk, hj']

private abbrev Factors := List (List ℤ × ℕ)
private abbrev denom : ℕ := 67108864

private noncomputable def logs (t : ℝ) : Factors → ℝ
  | [] => 0
  | (p, n) :: ds => (n : ℝ) * Real.log (hor t p) + logs t ds

private lemma logs_bound (ds : Factors) (cs : List ℕ) (t : ℝ)
    (hp : ∀ e ∈ ds, 0 < hor t e.1) :
    1000000000 * 281474976710656 * logs t ds ≤ ((tangents ds cs).map fun e =>
      (e.2.1 : ℝ) * e.1.foldr (fun (d : ℤ) y => (d : ℝ) + t * y) 0 - e.2.2).sum := by
  induction ds generalizing cs with
  | nil => simp [logs, tangents]
  | cons e ds ih =>
    obtain ⟨p, n⟩ := e
    have hh : p.foldr (fun (d : ℤ) y => (d : ℝ) + t * y) 0 = hor t p := by
      clear hp
      induction p <;> simp_all only [hor, List.foldr_nil, List.foldr_cons]
    have hl := line_bound (cs.headD 0) (y := hor t p) (hp _ (List.mem_cons_self ..))
    have hi := ih cs.tail (fun e he => hp e (List.mem_cons_of_mem _ he))
    have hn := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n : (0 : ℝ) ≤ _)
    simp only [tangents, logs, List.map_cons, List.sum_cons, hh, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hn, hi]

private lemma check_spec {ds : Factors} {a : ℕ} (h : Covers ds a 524288)
    (t : ℝ) (hp : ∀ e ∈ ds, 0 < hor t e.1) (hl : a ≤ 524288 * t) (hu : t ≤ 1) :
    logs t ds ≤ -(0.49748 * denom) := by
  obtain ⟨l, r, cs, h₁, h₂, hc⟩ := h t hl (by norm_num; linarith)
  have hle := ZhangZagier.checkCell_le hc h₁ h₂
  push_cast at hle
  norm_num [denom]
  linarith only [hle, logs_bound ds cs t hp]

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

-- The auxiliary polynomial is a product of integer polynomials in w = z(1 - z).
private def original : Factors := [
  ([0, 1], 15971357),
  ([-1, 1], 12416063),
  ([1, -3, 4, -2, 1], 476719),
  ([1, -6, 17, -27, 26, -16, 8, -3, 1], 123622),
  ([1, -11, 59, -199, 464, -780, 963, -878, 592, -298, 119, -47, 26, -17, 10, -4, 1], 40233),
  ([1, -8, 31, -73, 114, -123, 97, -62, 36, -18, 8, -3, 1], 2015),
  ([1, -10, 47, -133, 245, -296, 221, -80, -7, 16, -7, 7, -4, 0, 1], 15823),
  ([1, -6, 15, -17, 3, 12, -8, -3, 3, 1], 18671),
  ([1, -10, 47, -134, 254, -333, 310, -216, 130, -82, 56, -37, 20, -7, 3, -2, 1], 18993),
  ([1, -10, 48, -142, 283, -393, 384, -265, 134, -56, 22, -7, 1, 1], 17836),
  ([1, -11, 58, -190, 426, -683, 800, -695, 465, -271, 172, -122, 77, -37, 14, -4, 1], 17247),
  ([1, -11, 58, -190, 426, -684, 807, -717, 503, -306, 180, -102, 49, -18, 7, -3, 1], 12014),
  ([1, -12, 70, -257, 654, -1204, 1631, -1624, 1167, -578, 173, -5, -39, 46, -36, 19, -6, 1],
    10193),
  ([1, -10, 49, -151, 322, -497, 571, -501, 348, -199, 96, -39, 14, -4, 1], 2700),
  ([1, -11, 58, -188, 408, -607, 606, -366, 76, 64, -52, 3, 19, -17, 10, -4, 1], 3340),
  ([1, -11, 58, -189, 417, -646, 710, -552, 305, -127, 47, -18, 9, -5, 2], 3776),
  ([1, -12, 70, -257, 655, -1215, 1685, -1781, 1466, -969, 536, -259, 114, -46, 17, -5, 1],
    6407),
  ([-1, 9, -39, 102, -174, 195, -139, 57, -12, 1], 2154),
  ([-1, 13, -82, 327, -912, 1869, -2893, 3445, -3217, 2428, -1553, 884, -456, 210, -85, 29, -8,
    1], 1240),
  ([1, -11, 58, -189, 417, -645, 702, -522, 237, -23, -70, 89, -77, 55, -32, 15, -5, 1], 6559)]

-- Reduce each integer polynomial in w modulo w² - (3t - t²)w + t, retaining polynomial
-- coefficients in t. This avoids expanding high powers in the real numbers.
private def mulCoeffs (p : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: q => plus (sc a p) (0 :: mulCoeffs p q)

private lemma hor_mulCoeffs (t : ℝ) (p q : List ℤ) :
    hor t (mulCoeffs p q) = hor t p * hor t q := by
  induction q with
  | nil => simp [hor, mulCoeffs]
  | cons a q ih => simp only [mulCoeffs, hor_plus, hor_sc, hor, ih, Int.cast_zero]; ring

private def splitCoeffs : List ℤ → List ℤ × List ℤ
  | [] => ([], [])
  | a :: p =>
    let (u, v) := splitCoeffs p
    (a :: sc (-1) v, plus u (0 :: lin 3 (-1) v))

private lemma hor_splitCoeffs (t : ℝ) (p : List ℤ) :
    (hor t (splitCoeffs p).1, hor t (splitCoeffs p).2) = splitVal t p := by
  induction p with
  | nil => simp [hor, splitCoeffs, splitVal]
  | cons a p ih =>
    rw [splitVal, ← ih]
    simp only [splitCoeffs, hor, hor_plus, hor_sc, hor_lin, Int.cast_neg, Int.cast_one,
      Int.cast_zero, Int.cast_ofNat]
    congr 1 <;> ring

-- Drop trailing zeros before using list lengths in the reciprocal substitution.
private def trimCoeffs : List ℤ → List ℤ
  | [] => []
  | a :: p =>
    let q := trimCoeffs p
    if a == 0 && q.isEmpty then [] else a :: q

private lemma hor_trimCoeffs (t : ℝ) (p : List ℤ) : hor t (trimCoeffs p) = hor t p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [trimCoeffs]
    split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
      simp [hor, h.1, ← ih, h.2]
    next => simp only [hor, ih]

private def sqCoeffs (p : List ℤ) : List ℤ :=
  let (u, v) := splitCoeffs p
  trimCoeffs (plus (mulCoeffs u u) (0 :: plus (lin 3 (-1) (mulCoeffs u v)) (mulCoeffs v v)))

private lemma hor_sqCoeffs (t : ℝ) (p : List ℤ) : sqTerm t p = hor t (sqCoeffs p) := by
  rw [sqTerm, ← hor_splitCoeffs]
  simp only [sqCoeffs, hor_trimCoeffs, hor_plus, hor, hor_lin, hor_mulCoeffs, Int.cast_ofNat,
    Int.cast_zero, Int.cast_neg, Int.cast_one]
  ring

private lemma sq_table (t : ℝ) : List.Forall₂
    (fun e f => e.2 = f.2 ∧ sqTerm t e.1 = hor t f.1) original inside := by
  have ht : inside = original.map (fun e => (sqCoeffs e.1, e.2)) := by decide +kernel
  rw [ht]
  generalize original = ps
  induction ps with
  | nil => exact .nil
  | cons e ps ih => exact .cons ⟨rfl, hor_sqCoeffs _ _⟩ ih

private lemma unit_log_bound {z : ℂ} (hz : ‖z‖ = 1)
    (hn : evalFactors (z * (1 - z)) original ≠ 0) :
    Real.log (‖evalFactors (z * (1 - z)) original‖ ^ 2) ≤
      (denom : ℝ) * (-0.49748 + Real.log (max 1 (‖1 - z‖ ^ 2))) := by
  let t := ‖1 - z‖ ^ 2
  obtain ⟨hpos, hlog⟩ := log_of_nonzero original (w := z * (1 - z)) (by decide) hn
  obtain ⟨hq, hle⟩ := logs_correspond z hz original inside (sq_table t) hpos
  rw [hlog, hle]
  change logs t inside ≤ (denom : ℝ) * (-0.49748 + Real.log (max 1 t))
  have ht : 0 ≤ t := sq_nonneg _
  by_cases h : t ≤ 1
  · rw [max_eq_left h, Real.log_one, add_zero]
    have H := check_spec inner_cover t hq (by norm_num; linarith) h
    linarith
  · have ht1 := lt_of_not_ge h
    have ht0 : 0 < t := by linarith
    rw [max_eq_right ht1.le]
    have hnorm := norm_sub_le (1 : ℂ) z
    rw [norm_one, hz] at hnorm
    have ht4 : t ≤ 4 := by dsimp [t]; nlinarith [norm_nonneg (1 - z)]
    obtain ⟨hp, hr⟩ := reverse_logs inside ht0 hq
    have hlow : 1 / 4 ≤ t⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le ht0 ht4
    have hhigh : t⁻¹ ≤ 1 := (inv_le_one₀ ht0).mpr ht1.le
    have he : outside = revF inside ++ [([0, 1], denom - degSum inside)] := by decide +kernel
    have hout : ∀ e ∈ outside, 0 < hor t⁻¹ e.1 := by
      rw [he]; intro e hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hp e hmem
      · obtain rfl := List.mem_singleton.mp hmem
        simpa [hor] using inv_pos.mpr ht0
    have H := check_spec outer_cover t⁻¹ hout (by norm_num; linarith) hhigh
    rw [he, logs_append] at H
    simp only [logs, hor, Int.cast_zero, Int.cast_one, mul_zero, add_zero,
      mul_one, zero_add, Real.log_inv] at H
    have hd : degSum inside = 51861721 := by decide
    rw [hr, hd]; rw [hd] at H
    norm_num [denom] at H ⊢
    linarith only [H]

private lemma unit_bound
    {z : ℂ} (hz : ‖z‖ = 1) : ‖evalFactors (z * (1 - z)) original‖ ≤
    Real.exp (-0.24874) ^ denom * (max 1 ‖z‖ * max 1 ‖1 - z‖) ^ denom := by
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
      (Real.exp (-0.24874) * (max 1 ‖z‖ * max 1 ‖1 - z‖)) ^ denom := by
  rw [aux_aeval, ← aux_eval, mul_pow]
  apply circle_to_plane _ _ _ (by positivity) aux_deg _ z
  intro w hw
  rw [aux_eval]
  rcases hw with h | h
  · exact unit_bound h
  · simpa only [sub_sub_cancel, mul_comm (1 - w) w, mul_comm (max 1 ‖1 - w‖) (max 1 ‖w‖)] using
      unit_bound h

/-- **Flammang's lower bound for the Zhang–Zagier essential minimum.** For every real
$H < 0.24874$, only finitely many algebraic integers $\alpha$ satisfy
$h(\alpha) + h(1 - \alpha) \le H$, where $h$ is the absolute logarithmic Weil height.
Equivalently, $0.24874$ is at most the essential minimum of the Zhang–Zagier height
$h(\alpha) + h(1 - \alpha)$ on the algebraic integers: the supremum of the reals $H$ for which
only finitely many algebraic integers $\alpha$ have $h(\alpha) + h(1 - \alpha) \le H$. Decimals
denote exact rational numbers.

Source: Valérie Flammang, “On the Zhang-Zagier measure,” Int. J. Number Theory 14
(2018), no. 10, 2663–2671, Theorem 1, which is stated for algebraic integers only; also
recorded in teorth/optimizationproblems, `constants/82a.md`.
-/
public theorem flammang2018_le_zhangZagierEssentialMinimum :
    ∀ H : ℝ, H < 0.24874 →
      (zhangZagierSublevelSet H ∩ {α : AlgebraicClosure ℚ | IsIntegral ℤ α}).Finite := by
  intro H hH
  exact transfer_finite (auxPoly ℤ) aux_ne denom (by decide) 0.24874 aux_global hH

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
  exact flammang2018_le_zhangZagierEssentialMinimum H (hH.trans (by norm_num))

end MathlibExt.NumberTheory.Height
