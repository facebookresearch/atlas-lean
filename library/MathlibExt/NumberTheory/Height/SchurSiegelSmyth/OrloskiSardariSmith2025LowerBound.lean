/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.AbsoluteTrace
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.SchurLowerBound
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard01
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard02
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard03
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard04
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard05
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard06
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard07
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard08
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard09
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard10
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard11
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard12
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard13
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard14
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard15
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard16
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard17
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard18
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard19
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard20
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard21
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard22
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard23
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard24
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard25
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard26
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard27
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard28
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard29
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard30
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard31
import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Shard32
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The Orloski–Sardari–Smith lower trace bound

The absolute traces of totally positive algebraic integers are at least `1.80203` outside a finite
exceptional set, by a Fourier-moment certificate.

## References

* [B. J. Orloski, N. Talebizadeh Sardari and A. Smith, *New Lower Bounds for the
  Schur-Siegel-Smyth Trace Problem* (Corollary 1.9)][OrloskiSardariSmithTrace].
* [D. Niedbala Giraudin, *A new lower bound for the Schur–Siegel–Smyth trace problem*
  (§3, auxiliary polynomials)][GiraudinTrace].
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth

open scoped ComplexConjugate
open Finset Complex

-- The Cayley transform sends real points to the unit circle.
private noncomputable def cayley (x a b : ℝ) : ℂ := ((x - a : ℝ) - (b : ℂ) * I) / ((x - a : ℝ) +
    (b : ℂ) * I)

private lemma norm_cayley (x a b : ℝ) (hb : 0 < b) : ‖cayley x a b‖ = 1 := by
  let d : ℂ := ((x - a : ℝ) : ℂ) + b * I
  have hd : d ≠ 0 := by
    intro h
    have := congrArg im h
    simp [d] at this
    linarith
  have hh : conj d = (x - a : ℝ) - (b : ℂ) * I := by simp [d, sub_eq_add_neg]
  rw [cayley, ← hh]
  change ‖conj d / d‖ = 1
  rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hd)]

private lemma disk_gap {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 < r) :
    Real.sqrt r * ‖z - w‖ ≤ ‖1 - (r : ℂ) * z * conj w‖ := by
  have hs (u : ℂ) (h : ‖u‖ = 1) : normSq u = 1 := by rw [← Complex.sq_norm, h, one_pow]
  have hh : (1 * conj ((r : ℂ) * z * conj w)).re = r * (z * conj w).re := by
    simp [mul_assoc]
  have normeq : ‖1 - (r : ℂ) * z * conj w‖ ^ 2 = 1 + r ^ 2 - 2 * r * (z * conj w).re := by
    rw [Complex.sq_norm, normSq_sub, hh]
    simp [map_mul, hs z hz, hs w hw]
    ring
  have diff : ‖z - w‖ ^ 2 = 2 - 2 * (z * conj w).re := by
    simp [Complex.sq_norm, normSq_sub, hs z hz, hs w hw]
    ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt hr.le, diff, normeq]
  nlinarith [sq_nonneg (1 - r)]

private noncomputable def pole (x a b : ℝ) : ℂ := ((x - a : ℝ) : ℂ) + (b : ℂ) * I

private lemma pole_ne (x a b : ℝ) (hb : 0 < b) : pole x a b ≠ 0 := by
  intro h
  have := congrArg im h
  simp [pole] at this
  linarith

private lemma cayley_distance (x y a b : ℝ) (hb : 0 < b) :
    ‖cayley x a b - cayley y a b‖ = 2 * b * |x - y| / (‖pole x a b‖ * ‖pole y a b‖) := by
  have he : (cayley x a b - cayley y a b) * (pole x a b * pole y a b) =
      2 * (b : ℂ) * I * ((x - y : ℝ) : ℂ) := by
    unfold cayley
    change (_ / pole x a b - _ / pole y a b) * _ = _
    field_simp [pole_ne _ _ _ hb]
    simp only [pole, ofReal_sub]
    ring
  apply (eq_div_iff (mul_ne_zero (norm_ne_zero_iff.mpr (pole_ne x a b hb))
    (norm_ne_zero_iff.mpr (pole_ne y a b hb)))).mpr
  simpa only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hb, norm_I, mul_one,
    Complex.norm_ofNat] using congrArg norm he

private lemma pair_log (x y a b : ℝ) (hb : 0 < b) (hxy : x ≠ y) {r : ℝ} (hr : 0 < r) :
    Real.log |x - y| + Real.log (2 * b) + Real.log r / 2 - Real.log ‖pole x a b‖ -
      Real.log ‖pole y a b‖ ≤ Real.log ‖1 - (r : ℂ) * cayley x a b * conj (cayley y a b)‖ := by
  have h := disk_gap (norm_cayley x a b hb) (norm_cayley y a b hb) hr
  rw [cayley_distance x y a b hb] at h
  have hx := norm_pos_iff.mpr (pole_ne x a b hb)
  have hy := norm_pos_iff.mpr (pole_ne y a b hb)
  have hdiff := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hp : 0 < Real.sqrt r * (2 * b * |x - y| / (‖pole x a b‖ * ‖pole y a b‖)) := by positivity
  have hh := Real.log_le_log hp h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hdiff.ne', Real.log_mul hx.ne' hy.ne', Real.log_sqrt hr.le] at hh
  linarith

private noncomputable def blend (t : ℝ) (v w : ℂ) : ℂ := ((1 - t : ℝ) : ℂ) * v + (t : ℂ) * w

private lemma norm_blend (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (v w : ℂ) :
    ‖blend t v w‖ ≤ (1 - t) * ‖v‖ + t * ‖w‖ := by
  unfold blend
  refine (norm_add_le _ _).trans_eq ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
      Real.norm_of_nonneg (sub_nonneg.mpr hu)]

private lemma pow_diff {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : a ^ (k + 1) - b ^ (k + 1) = (a ^ k - b ^ k) * a + b ^ k * (a - b) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    simp [ha, hb, add_mul, ih]

private lemma interp_powers {z a b : ℂ} {t h : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hh : 0 ≤ h)
    (herr : ‖z - blend t a b‖ ≤ 2 * t * (1 - t) * h ^ 2) (hgap : ‖b - a‖ ≤ 2 * h) (k : ℕ) :
    ‖z ^ k - blend t (a ^ k) (b ^ k)‖ ≤ 2 * k ^ 2 * t * (1 - t) * h ^ 2 := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr hu
  induction k with
  | zero => simp [blend]
  | succ k ih =>
    let A := blend t (a ^ k) (b ^ k)
    let B := blend t a b
    have hA : ‖A‖ ≤ 1 := by
      simpa [A, ha, hb, norm_pow] using norm_blend t ht hu (a ^ k) (b ^ k)
    have he : z ^ (k + 1) - blend t (a ^ (k + 1)) (b ^ (k + 1)) =
        z * (z ^ k - A) + (z - B) * A - ((t * (1 - t) : ℝ) : ℂ) * (b - a) * (b ^ k - a ^ k) := by
      simp only [A, B, blend, ofReal_sub, ofReal_one, ofReal_mul]
      ring
    rw [he]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
    simp only [norm_mul, hz, one_mul, norm_real, Real.norm_of_nonneg (mul_nonneg ht h1)]
    have he1 := mul_le_mul herr hA (norm_nonneg _) (by positivity)
    have he2 := mul_le_mul hgap ((pow_diff hb ha k).trans
      (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg k))) (norm_nonneg _) (by positivity)
    have he3 := mul_le_mul_of_nonneg_left he2 (mul_nonneg ht h1)
    dsimp only [A, B] at *
    push_cast
    linarith only [ih, he1, he3]

-- Two rational endpoints on the line determine a short arc on the unit circle.
private lemma pole_lower (x a b : ℝ) (hb : 0 ≤ b) : b ≤ ‖pole x a b‖ := by
  have h := Complex.abs_im_le_norm (pole x a b)
  simpa [pole, abs_of_nonneg hb] using h

private lemma cayley_chord {l r t : ℝ} (hlr : l ≤ r) (ht : 0 ≤ t) (hu : t ≤ 1)
    (a b q : ℝ) (hb : 0 < b) (hbq : b ≤ q)
    (hq : ∀ y : ℝ, l ≤ y → y ≤ r → q ≤ ‖pole y a b‖) (k : ℕ) :
    let x := (1 - t) * l + t * r
    ‖cayley x a b ^ k - blend t (cayley l a b ^ k) (cayley r a b ^ k)‖ ≤
      (k : ℝ) ^ 2 * (b / (2 * q ^ 3)) * (r - l) ^ 2 := by
  dsimp only
  let x := (1 - t) * l + t * r
  let d := fun u : ℝ ↦ pole u a b
  have hp (u : ℝ) : 0 < ‖d u‖ := (hb.trans_le (pole_lower u a b hb.le))
  have hrange := sub_nonneg.mpr hlr
  have h01 := sub_nonneg.mpr hu
  have hid (u : ℝ) : cayley u a b = 1 - 2 * b * I / d u := by
    unfold cayley
    change _ / d u = _
    field_simp [show d u ≠ 0 from pole_ne _ _ _ hb]
    dsimp [d, pole]
    push_cast
    ring
  have he : cayley x a b - blend t (cayley l a b) (cayley r a b) =
      (2 * b * I) * ((t * (1 - t) * (r - l) ^ 2 : ℝ) : ℂ) / (d x * d l * d r) := by
    rw [hid, hid, hid]
    unfold blend
    field_simp [show d x ≠ 0 from pole_ne _ _ _ hb, show d l ≠ 0 from pole_ne _ _ _ hb,
      show d r ≠ 0 from pole_ne _ _ _ hb]
    dsimp [x, d, pole]
    push_cast
    ring
  have hq0 : 0 < q := hb.trans_le hbq
  have hx₁ : l ≤ x := by dsimp [x]; nlinarith [mul_nonneg ht hrange]
  have hx₂ : x ≤ r := by dsimp [x]; nlinarith [mul_nonneg h01 hrange]
  have qx := hq x hx₁ hx₂
  have ql := hq l (le_refl _) hlr
  have qr := hq r hlr (le_refl _)
  have qp : q * q ≤ ‖d l‖*‖d r‖ := mul_le_mul ql qr hq0.le (hp l).le
  have hbig : q * (q * q) ≤ ‖d x‖*(‖d l‖*‖d r‖) :=
    mul_le_mul qx qp (mul_nonneg hq0.le hq0.le) (hp x).le
  let kappa := Real.sqrt (b / q ^ 3)
  have hk : 0 ≤ kappa := Real.sqrt_nonneg _
  have hk2 : kappa ^ 2 = b / q ^ 3 := Real.sq_sqrt (by positivity)
  have hch : ‖cayley x a b - blend t (cayley l a b) (cayley r a b)‖ ≤
      2 * t * (1 - t) * ((r - l) * kappa) ^ 2 := by
    rw [he, norm_div]
    simp only [norm_mul, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg hb.le,
      norm_I, mul_one, Real.norm_of_nonneg (mul_nonneg (mul_nonneg ht h01) (sq_nonneg _))]
    rw [mul_assoc ‖d x‖, mul_pow, hk2]
    calc
      _ ≤ 2 * b * (t * (1 - t) * (r - l) ^ 2) / (q * (q * q)) := by gcongr
      _ = _ := by ring
  have hgap : ‖cayley r a b - cayley l a b‖ ≤ 2 * ((r - l) * kappa) := by
    rw [cayley_distance _ _ _ _ hb, abs_of_nonneg hrange]
    have hb' : b / q ^ 2 ≤ kappa := by
      apply le_of_sq_le_sq _ hk
      rw [hk2]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hbq hb.le]
    calc
      _ ≤ 2 * b * (r - l) / (q * q) := by rw [mul_comm ‖d r‖]; gcongr
      _ = 2 * (r - l) * (b / q ^ 2) := by ring
      _ ≤ 2 * (r - l) * kappa := by gcongr
      _ = _ := by ring
  have hh := interp_powers ht hu (norm_cayley x a b hb) (norm_cayley l a b hb)
    (norm_cayley r a b hb) (mul_nonneg hrange hk) hch hgap k
  refine hh.trans ?_
  rw [mul_pow, hk2]
  have h₄ : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h₅ := mul_le_mul_of_nonneg_right h₄
    (by positivity : 0 ≤ 2 * (k : ℝ) ^ 2 * ((r - l) ^ 2 * (b / q ^ 3)))
  linear_combination h₅

namespace TraceCertificate2025

private def gauss (p : Gaussian) : ℂ := ⟨p.1, p.2⟩
private def coeff (p : Gaussian) : ℂ := ⟨p.1, -(p.2 : ℝ)⟩
private noncomputable def rotation (u v d : ℤ) : ℂ := ⟨(u : ℝ) / d, (v : ℝ) / d⟩

private def modes : List Gaussian → List (ℕ × Gaussian)
  | [] => []
  | c::cs => (cs.length + 1, c)::modes cs

private noncomputable def evalModes (g : List Gaussian) (z : ℂ) :=
  ((modes g).map fun (k, c) ↦ coeff c * z ^ k).sum

private lemma horner_modes (g : List Gaussian) (z p : ℂ) :
    z * g.foldl (fun y c ↦ coeff c + z * y) p = z ^ (g.length + 1) * p + evalModes g z := by
  induction g generalizing p with
  | nil => simp [evalModes, modes]
  | cons c cs ih => simp only [List.foldl_cons, ih, List.length_cons, evalModes, modes,
      List.map_cons,
      List.sum_cons]; ring

private lemma endpoint_parts (s : ℕ) :
    let (u, v, d) := unitParts s
    0 < d ∧ rotation u v d = cayley ((s : ℝ) / S) 1 (3 / 2) := by
  dsimp [unitParts, partsZ]
  constructor
  · nlinarith [sq_nonneg (2 * ((s : ℤ) - S))]
  · symm
    unfold cayley
    apply (div_eq_iff ?_).mpr
    · apply Complex.ext <;>
        simp [rotation, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;>
        field_simp <;> nlinarith [sq_nonneg (2 * ((s : ℝ) - 16384))]
    · exact pole_ne _ _ _ (by norm_num)

private lemma fourier_le_mass (x : ℝ) : (evalModes gRev (cayley x 1 (3 / 2))).re ≤
    2000000000000 := by
  let z := cayley x 1 (3 / 2)
  have hz : ‖z‖ = 1 := norm_cayley _ _ _ (by norm_num)
  have he (ps : List (ℕ × Gaussian)) :
      ((ps.map fun p ↦ coeff p.2 * z ^ p.1).sum).re ≤
      ((ps.map (fun p ↦ p.2.1.natAbs + p.2.2.natAbs)).sum : ℕ) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have h := Complex.re_le_norm (coeff p.2 * z ^ p.1)
      rw [norm_mul, norm_pow, hz, one_pow, mul_one] at h
      have hh := Complex.norm_le_abs_re_add_abs_im (coeff p.2)
      simp only [List.map_cons, List.sum_cons, add_re, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
      dsimp [coeff] at hh
      rw [abs_neg] at hh
      exact add_le_add (h.trans hh) ih
  have h : ((modes gRev).map (fun p ↦ p.2.1.natAbs + p.2.2.natAbs)).sum ≤ 2000000000000 := by
    decide +kernel
  exact (he (modes gRev)).trans (by exact_mod_cast h)


-- Polynomial evaluation respects reduction modulo the difference of the two abscissae.
private def pairMod (m : ℤ) (a b : Gaussian) := Int.ModEq m a.1 b.1 ∧ Int.ModEq m a.2 b.2

private lemma times_mod {m : ℤ} {a a' b b' : Gaussian} (ha : pairMod m a a')
    (hb : pairMod m b b') : pairMod m (times a b) (times a' b') :=
  ⟨(ha.1.mul hb.1).sub (ha.2.mul hb.2), (ha.1.mul hb.2).add (ha.2.mul hb.1)⟩

private lemma numerator_mod {m x y : ℤ} (h : Int.ModEq m x y) (t : FourierTree) :
    Int.ModEq m (numerator x t) (numerator y t) := by
  let u := fun s : ℤ ↦ (2 : ℤ) * (s - S)
  let v : ℤ := 3 * S
  have hu : Int.ModEq m (u x) (u y) := (h.sub_right _).mul_left _
  have hxy : pairMod m ((partsZ x).1, (partsZ x).2.1) ((partsZ y).1, (partsZ y).2.1) :=
    ⟨(hu.mul hu).sub_right _, (hu.mul_left _).mul_right _⟩
  have hd : Int.ModEq m (partsZ x).2.2 (partsZ y).2.2 := (hu.mul hu).add_right _
  let f (s : ℤ) := treeEval ((partsZ s).1, (partsZ s).2.1) (partsZ s).2.2
  have go (tr : FourierTree) : pairMod m (f x tr).p (f y tr).p ∧
      pairMod m (f x tr).zB (f y tr).zB ∧ Int.ModEq m (f x tr).dB (f y tr).dB := by
    induction tr with
    | leaf c => exact ⟨⟨.rfl, .rfl⟩, hxy, hd⟩
    | node l r il ir =>
      have w := times_mod ir.2.1 il.1
      exact ⟨⟨w.1.add (il.2.2.mul ir.1.1), w.2.add (il.2.2.mul ir.1.2)⟩,
        times_mod il.2.1 ir.2.1, il.2.2.mul ir.2.2⟩
  exact (hxy.1.mul (go t).1.1).sub (hxy.2.mul (go t).1.2)

private lemma gauss_times (a b : Gaussian) : gauss (times a b) = gauss a * gauss b := by
  apply Complex.ext <;> simp [gauss, times, Complex.mul_re, Complex.mul_im]

private lemma fold_shift (g : List Gaussian) (z p : ℂ) :
    g.foldl (fun y c ↦ coeff c + z * y) p = z ^ g.length * p + g.foldl (fun y c ↦ coeff c +
      z * y) 0 := by
  induction g generalizing p with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (coeff c + z * 0), List.length_cons, pow_succ]
    ring

private lemma tree_value (uv : Gaussian) (d : ℤ) (t : FourierTree) (z : ℂ)
    (hz : gauss uv = d * z) :
    let ls := leaves t
    let b := treeEval uv d t
    b.dB = d ^ ls.length ∧ gauss b.zB = (d * z) ^ ls.length ∧
      d * gauss b.p = b.dB * ls.foldl (fun y c ↦ coeff c + z * y) 0 := by
  induction t with
  | leaf c =>
    refine ⟨by simp [treeEval, leaves], by simpa [treeEval, leaves] using hz, ?_⟩
    simp only [treeEval, leaves, List.foldl_cons, List.foldl_nil, mul_zero, add_zero]
    congr 1
    apply Complex.ext <;> simp [gauss, coeff]
  | node l r il ir =>
    let L := treeEval uv d l
    let H := treeEval uv d r
    have hdL : L.dB = d ^ (leaves l).length := il.1
    have hdH : H.dB = d ^ (leaves r).length := ir.1
    have hG : gauss (joinBlock L H).p = gauss H.zB * gauss L.p + (L.dB : ℂ) * gauss H.p := by
      rw [← gauss_times]
      apply Complex.ext <;> simp [joinBlock, gauss, Complex.mul_re, Complex.mul_im]
    simp only [treeEval, leaves, List.length_append, pow_add, List.foldl_append]
    refine ⟨by change L.dB * H.dB = _; rw [hdL, hdH], ?_, ?_⟩
    · simp only [joinBlock, gauss_times, il.2.1, ir.2.1]
    · change (d : ℂ) * gauss (joinBlock L H).p = ((L.dB * H.dB : ℤ) : ℂ) * _
      rw [hG, fold_shift (leaves r) z, Int.cast_mul]
      have hzH : gauss H.zB = (H.dB : ℂ) * z ^ (leaves r).length := by
        rw [hdH, Int.cast_pow]; exact ir.2.1.trans (mul_pow ..)
      rw [hzH]
      linear_combination (H.dB : ℂ) * z ^ (leaves r).length * il.2.2 + (L.dB : ℂ) * ir.2.2

private lemma numerator_value (s : ℕ) :
    (numerator s coefficientTree : ℂ).re = ((partsZ s).2.2 : ℝ) ^ 400 *
      (evalModes gRev (cayley ((s : ℝ) / S) 1 (3 / 2))).re := by
  let uv : Gaussian := ((partsZ s).1, (partsZ s).2.1)
  let d := (partsZ s).2.2
  let z := cayley ((s : ℝ) / S) 1 (3 / 2)
  let b := treeEval uv d coefficientTree
  obtain ⟨hd, he⟩ := endpoint_parts s
  change rotation uv.1 uv.2 d = z at he
  have huv : gauss uv = (d : ℂ) * z := by
    rw [← he]
    have h0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 from hd.ne')
    apply Complex.ext <;> simp [gauss, rotation, Complex.mul_re, Complex.mul_im] <;> field_simp
  obtain ⟨hden, _, hval⟩ := tree_value uv d coefficientTree z huv
  have hlen : gRev.length = 400 := by decide +kernel
  change b.dB = d ^ gRev.length at hden
  change (d : ℂ) * gauss b.p = (b.dB : ℂ) * gRev.foldl (fun y c ↦ coeff c + z * y) 0 at hval
  have hn : (numerator s coefficientTree : ℝ) = (gauss uv * gauss b.p).re := by
    change ((uv.1 * b.p.1 - uv.2 * b.p.2 : ℤ) : ℝ) = _
    simp [gauss, Complex.mul_re]
  have hg : z * gRev.foldl (fun y c ↦ coeff c + z * y) 0 = evalModes gRev z := by
    simpa using horner_modes gRev z 0
  have hz : gauss uv * gauss b.p = (d : ℂ) ^ 400 * evalModes gRev z := by
    rw [huv, mul_comm (d : ℂ) z, mul_assoc, hval, mul_left_comm, hg, hden, hlen, Int.cast_pow]
  change (numerator s coefficientTree : ℝ) = _
  have hc (j : ℤ) (w : ℂ) : ((j : ℂ) * w).re = (j : ℝ) * w.re := by simp [Complex.mul_re]
  rw [hn, hz, ← Int.cast_pow, hc, Int.cast_pow]

private lemma origin_checked : numerator origin coefficientTree = originValue := by decide +kernel

private lemma residue_le (u m : ℤ) (hu : 0 ≤ u) : u % m ≤ u := by
  lift u to ℕ using hu
  cases m with
  | ofNat k => exact Int.ofNat_le.mpr (Nat.mod_le u k)
  | negSucc k =>
    rw [show Int.negSucc k = -(↑(k + 1) : ℤ) from rfl, Int.emod_neg]
    exact_mod_cast Nat.mod_le u (k + 1)

private lemma fourier_sound (s : ℕ) :
    (evalModes gRev (cayley ((s : ℝ) / S) 1 (3 / 2))).re ≤ (fourier s : ℝ) := by
  let d : ℤ := (partsZ s).2.2 ^ 400
  let cap := 2 * W * d
  let v := numerator s coefficientTree
  let m := origin - (s : ℤ)
  obtain ⟨hpos, _⟩ := endpoint_parts s
  have hd : 0 < d := pow_pos hpos _
  have hv := numerator_value s
  change (v : ℝ) = ((partsZ s).2.2 : ℝ) ^ 400 * _ at hv
  rw [← Int.cast_pow] at hv
  have hb : v ≤ cap := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [hv]
    change _ ≤ ((2 * W * d : ℤ) : ℝ)
    simp only [Int.cast_mul, Int.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_left (fourier_le_mass ((s : ℝ) / S))
      (by exact_mod_cast hd.le : 0 ≤ (d : ℝ))
    change (d : ℝ) * _ ≤ _
    linear_combination hh
  have hmod : Int.ModEq m (s : ℤ) origin := Int.modEq_iff_dvd.mpr (dvd_refl _)
  have hm : (cap - v)%m = (cap - originValue)%m := by
    rw [← origin_checked]
    exact ((numerator_mod hmod coefficientTree).sub_left cap).eq
  have hres := residue_le (cap - v) m (sub_nonneg.mpr hb)
  rw [hm] at hres
  have hup : v ≤ cap - (cap - originValue)%m := by omega
  let u := cap - (cap - originValue)%m
  have hceil : v ≤ (u / d + 1) * d := hup.trans (Int.lt_ediv_add_one_mul_self u hd).le
  have hR : (v : ℝ) ≤ ((u / d + 1 : ℤ) : ℝ) * (d : ℝ) := by exact_mod_cast hceil
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hd : (0 : ℝ)<d)
  rw [← hv, mul_comm]
  exact hR

private def moment2 (g : List Gaussian) : ℕ :=
  ((modes g).map fun (k, c) ↦ k ^ 2 * (c.1.natAbs + c.2.natAbs)).sum

private lemma evalModes_upper (g : List Gaussian) {l r t : ℝ} (hlr : l ≤ r) (ht : 0 ≤ t)
    (hu : t ≤ 1) (q : ℝ) (hbq : 3 / 2 ≤ q)
    (hq : ∀ y : ℝ, l ≤ y → y ≤ r → q ≤ ‖pole y 1 (3 / 2)‖) :
    let f := fun x ↦ (evalModes g (cayley x 1 (3 / 2))).re
    f ((1 - t) * l + t * r) ≤ (1 - t) * f l + t * f r + moment2 g * (3 / (4 * q ^ 3)) *
      (r - l) ^ 2 := by
  let z := fun x ↦ cayley x 1 (3 / 2)
  have each (k : ℕ) (c : Gaussian) :
      (coeff c * z ((1 - t) * l + t * r) ^ k).re ≤
      (1 - t) * (coeff c * z l ^ k).re + t * (coeff c * z r ^ k).re +
      ((k ^ 2 * (c.1.natAbs + c.2.natAbs) : ℕ) : ℝ) * (3 / (4 * q ^ 3)) * (r - l) ^ 2 := by
    have hc := cayley_chord hlr ht hu 1 (3 / 2) q (by norm_num) hbq hq k
    have hcoeff := Complex.norm_le_abs_re_add_abs_im (coeff c)
    change _ ≤ |(c.1 : ℝ)| + |-(c.2 : ℝ)| at hcoeff
    rw [abs_neg] at hcoeff
    let gap := z ((1 - t) * l + t * r) ^ k - blend t (z l ^ k) (z r ^ k)
    have hg : ‖gap‖ ≤ (k : ℝ) ^ 2 * ((3 / 2) / (2 * q ^ 3)) * (r - l) ^ 2 := hc
    have he := (Complex.re_le_norm (coeff c * gap)).trans ((norm_mul _ _).le.trans
      (mul_le_mul hcoeff hg (norm_nonneg _) (by positivity)))
    have ident : coeff c * gap = coeff c * z ((1 - t) * l + t * r) ^ k -
        (((1 - t : ℝ) : ℂ) * (coeff c * z l ^ k) + (t : ℂ) *
          (coeff c * z r ^ k)) := by simp only [gap, blend];ring
    rw [ident] at he
    have hre (r : ℝ) (w : ℂ) : ((r : ℂ) * w).re = r * w.re := by simp [Complex.mul_re]
    simp only [sub_re, add_re, hre] at he
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    linear_combination he
  have go (ls : List (ℕ × Gaussian)) :
      ((ls.map fun (k, c) ↦ coeff c * z ((1 - t) * l + t * r) ^ k).sum).re ≤
      (1 - t) * ((ls.map fun (k, c) ↦ coeff c * z l ^ k).sum).re+
      t * ((ls.map fun (k, c) ↦ coeff c * z r ^ k).sum).re+
      ((ls.map fun (k, c) ↦ k ^ 2 * (c.1.natAbs + c.2.natAbs)).sum : ℕ) * (3 / (4 * q ^ 3)) *
        (r - l) ^ 2 := by
    induction ls with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨k, c⟩ := p
      simp only [List.map_cons, List.sum_cons, add_re, Nat.cast_add]
      linear_combination each k c + ih
  exact go (modes g)

end TraceCertificate2025

open TraceCertificate2025

-- Guarded integer lower bounds on exponentials, used only for the fixed log lookup table.
private abbrev E : ℕ := 10 ^ 26
private def lowerSq : ℕ → ℕ → ℕ
  | 0, y => y
  | n + 1, y => lowerSq n (y * y / E)
private def expLow (k : ℕ) : ℕ := lowerSq 32 (E + E * k / (R * 2 ^ 32))

private lemma lowerSq_le (n y : ℕ) (r : ℝ) (hy : (y : ℝ) ≤ E * Real.exp r) :
    (lowerSq n y : ℝ) ≤ E * Real.exp (2 ^ n * r) := by
  induction n generalizing y r with
  | zero => simpa [lowerSq] using hy
  | succ n ih =>
    rw [show (2 : ℝ) ^ (n + 1) * r = 2 ^ n * (r + r) by ring]
    apply ih
    have h : ((y * y / E : ℕ) : ℝ) * E ≤ (y : ℝ) * y := by
      exact_mod_cast Nat.div_mul_le_self (y * y) E
    rw [Real.exp_add]
    apply le_of_mul_le_mul_right _ (by norm_num [E] : (0 : ℝ) < E)
    exact h.trans ((mul_self_le_mul_self (by positivity) hy).trans_eq (by ring))

private lemma expLow_le (k : ℕ) : (expLow k : ℝ) ≤ E * Real.exp ((k : ℝ) / R) := by
  rw [show (k : ℝ) / R = 2 ^ 32 * ((k : ℝ) / (R * 2 ^ 32)) by norm_num [R]; ring]
  apply lowerSq_le
  have h : ((E * k / (R * 2 ^ 32) : ℕ) : ℝ) * (R * 2 ^ 32 : ℕ) ≤ (E : ℝ) * k := by
    exact_mod_cast Nat.div_mul_le_self (E * k) (R * 2 ^ 32)
  push_cast at h ⊢
  have hh := Real.add_one_le_exp ((k : ℝ) / (R * 2 ^ 32))
  have := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ E by positivity)
  norm_num [E, R] at *
  linarith

private def logOK (k : ℕ) := decide ((B + k) * E ≤ B * expLow (logIndex logs k))
private theorem log_checks : (List.range (B + 1)).all logOK := by decide +kernel

private theorem log_table {k : ℕ} (h : k ≤ B) :
    Real.log (((B + k : ℕ) : ℝ) / B) ≤ ((logIndex logs k : ℕ) : ℝ) / R := by
  have hh := List.all_eq_true.mp log_checks k (List.mem_range.mpr (Nat.lt_succ_of_le h))
  change decide _ = true at hh
  have he := of_decide_eq_true hh
  have he' : ((B + k : ℕ) : ℝ) * E ≤ (B : ℝ) * expLow (logIndex logs k) := by exact_mod_cast he
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  apply (div_le_iff₀ (by positivity)).mpr
  have hx := mul_le_mul_of_nonneg_left (expLow_le (logIndex logs k))
    (show (0 : ℝ) ≤ B by positivity)
  apply le_of_mul_le_mul_right _ (by norm_num [E] : (0 : ℝ) < E)
  exact (he'.trans hx).trans_eq (by ring)

-- The log slope is chosen for accuracy; only its index being in range matters for soundness.
private lemma base_log (u v k : ℕ) (hk : k ≤ B) :
    (R : ℝ) * Real.log ((2 ^ u * (B + k : ℕ) : ℕ) / (2 ^ v * B : ℕ) : ℝ) ≤
      (logIndex logs k : ℕ) + (u : ℝ) * 69314719 - (v : ℝ) * 69314718 := by
  have hm := (le_div_iff₀ (by norm_num [R] : (0 : ℝ) < R)).mp (log_table hk)
  have hhi : (R : ℝ) * Real.log 2 ≤ 69314719 := by
    norm_num [R]; linarith [Real.log_two_lt_d9]
  have hlo : 69314718 ≤ (R : ℝ) * Real.log 2 := by
    norm_num [R]; linarith [Real.log_two_gt_d9]
  have h1 := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) u)
  have h2 := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) v)
  rw [Real.log_div (by positivity) (by positivity)] at hm
  push_cast
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast at hm
  simp only [R, Nat.cast_ofNat] at h1 h2
  linarith only [hm, h1, h2]

private lemma combine_tangent {F V M w x A B lo hi t R : ℝ}
    (hb : R * V ≤ M) (h1 : x * w ≤ ((1 - t) * A + t * B) * w)
    (h2 : (1 - t) * (A * w) ≤ (1 - t) * lo) (h3 : t * (B * w) ≤ t * hi)
    (h4 : R * (F - V) ≤ x * w - R) :
    R * F ≤ (1 - t) * (M - R + lo) + t * (M - R + hi) := by
  linarith only [hb, h1, h2, h3, h4]

private lemma affine_log {L U d : ℕ} (hd : 0 < d) {x t : ℝ} (hx : 0 < x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (h : d * x ≤ (1 - t) * L + t * U) (u v k : ℕ) (hk : k ≤ B) :
    let top := 2 ^ u * (B + k)
    let bot := 2 ^ v * B
    let K : ℤ := (logIndex logs k : ℕ) + (u : ℤ) * 69314719 - (v : ℤ) * 69314718 - R
    (R : ℝ) * Real.log x ≤ (1 - t) * (K + ((L * R * bot + top * d - 1) / (top * d) : ℕ) : ℤ) +
      t * (K + ((U * R * bot + top * d - 1) / (top * d) : ℕ) : ℤ) := by
  let top := 2 ^ u * (B + k)
  let bot := 2 ^ v * B
  have htop : 0 < top := by dsimp [top]; positivity
  have hbot : 0 < bot := by dsimp [bot]; positivity
  have hbase := base_log u v k hk
  change (R : ℝ) * Real.log ((top : ℝ) / bot) ≤ _ at hbase
  have htan := Real.log_le_sub_one_of_pos (div_pos hx (by positivity : (0 : ℝ) < top / bot))
  rw [Real.log_div hx.ne' (by positivity)] at htan
  have bound (V : ℕ) : ((V : ℝ) / d) * ((R : ℝ) * bot / top) ≤ ((V * R * bot + top * d - 1) /
      (top * d) : ℕ) := by
    have h0 := (ceilDiv_le_iff_le_mul (b := V * R * bot) (Nat.mul_pos htop hd)).mp le_rfl
    rw [Nat.ceilDiv_eq_add_pred_div, mul_comm (top * d)] at h0
    have h1 : (V : ℝ) * R * bot ≤ ((V * R * bot + top * d - 1) / (top * d) : ℕ) *
      ((top : ℝ) * d) := by exact_mod_cast h0
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have ht0 : (0 : ℝ) < top := by exact_mod_cast htop
    field_simp
    linarith only [h1]
  have h0 : x ≤ (1 - t) * ((L : ℝ) / d) + t * ((U : ℝ) / d) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ (by exact_mod_cast hd)]
    simpa only [mul_comm x] using h
  have h1 := mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ (R : ℝ) * bot / top)
  have h2 := mul_le_mul_of_nonneg_left (bound L) (sub_nonneg.mpr ht')
  have h3 := mul_le_mul_of_nonneg_left (bound U) ht
  have h4 := mul_le_mul_of_nonneg_left htan (by positivity : 0 ≤ (R : ℝ))
  dsimp only
  change _ ≤ (1 - t) * (↑(_ + ((L * R * bot + top * d - 1) / (top * d) : ℕ) : ℤ) : ℝ) +
    t * (↑(_ + ((U * R * bot + top * d - 1) / (top * d) : ℕ) : ℤ) : ℝ)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  simp only [div_div_eq_mul_div] at h4
  apply combine_tangent hbase h1 h2 h3
  calc
    _ ≤ _ := h4
    _ = _ := by ring

private lemma interp_step {a b t l r e y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (h : |y - ((1 - t) * l + t * r)| ≤ t * e) (c : ℝ) :
    |((1 - t) * a + t * b) * y + c -
      ((1 - t) * (l * a + c) + t * (r * b + c))| ≤
      t * (b * e + (b - a) * |r - l|) := by
  let x := (1 - t) * a + t * b
  have hx : 0 ≤ x := by unfold x; have := ha.trans hab; have := sub_nonneg.mpr hu; positivity
  have hb : x ≤ b := by unfold x; nlinarith
  rw [show ((1 - t) * a + t * b) * y + c -
      ((1 - t) * (l * a + c) + t * (r * b + c)) =
      x * (y - ((1 - t) * l + t * r)) - t * (1 - t) * (b - a) * (r - l) by
        unfold x; ring]
  refine (abs_sub _ _).trans ?_
  have := sub_nonneg.mpr hu
  have := sub_nonneg.mpr hab
  rw [abs_mul, abs_of_nonneg hx, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ t * (1 - t) * (b - a))]
  have h₁ := mul_le_mul hb h (abs_nonneg _) (ha.trans hab)
  have h₂ := mul_nonneg (sq_nonneg t) (mul_nonneg (sub_nonneg.mpr hab) (abs_nonneg (r - l)))
  linarith only [h₁, h₂]

private noncomputable def value (p : List ℤ) (x : ℝ) := p.foldl (fun y c ↦ x * y + c) 0

-- |P(x)| has an affine upper enclosure from the two integer endpoint numerators.
private lemma poly_enclosed {a b : ℕ} (hab : a ≤ b) {x t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : S * x = (1 - t) * a + t * b) (p : List ℤ) :
    let z := polyBox a b p
    0 < z.den ∧ z.den * |value p x| ≤ (1 - t) * z.left.natAbs + t *
      (z.right.natAbs + z.err : ℕ) := by
  let step (z : Box) (c : ℤ) : Box :=
    let d := z.den * S
    ⟨a * z.left + c * d, b * z.right + c * d, b * z.err + (b - a) * (z.right - z.left).natAbs, d⟩
  let rel (z : Box) (v : ℝ) : Prop := 0 < z.den ∧
    |z.den * v - ((1 - t) * z.left + t * z.right)| ≤ t * z.err
  have move (z : Box) (v : ℝ) (h : rel z v) (c : ℤ) : rel (step z c) (x * v + c) := by
    obtain ⟨hd, he⟩ := h
    constructor
    · exact Nat.mul_pos hd (by decide)
    · dsimp only [step]
      push_cast [Nat.cast_sub hab, Nat.cast_natAbs, Int.cast_abs]
      convert interp_step (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) ht hu he
        ((c : ℝ) * (z.den * S)) using 3 <;> (try rw [← hx]) <;> norm_num [S] at * <;> ring
  have go (cs : List ℤ) (z : Box) (v : ℝ) (h : rel z v) :
      rel (cs.foldl step z) (cs.foldl (fun y c ↦ x * y + c) v) := by
    induction cs generalizing z v with
    | nil => exact h
    | cons c cs ih => exact ih _ _ (move _ _ h c)
  let z := polyBox a b p
  obtain ⟨hd, he⟩ := go p ⟨0, 0, 0, 1⟩ 0 (by simp [rel])
  change |(z.den : ℝ) * value p x - ((1 - t) * z.left + t * z.right)| ≤ t * z.err at he
  refine ⟨hd,?_⟩
  have h' := (abs_sub_abs_le_abs_sub _ _).trans he
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h'
  have h'' := abs_add_le ((1 - t) * z.left : ℝ) (t * z.right)
  rw [abs_mul, abs_mul t, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr hu)] at h''
  change (z.den : ℝ) * _ ≤ (1 - t) * z.left.natAbs + t * (z.right.natAbs + z.err : ℕ)
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  linarith only [h', h'']

private lemma tangent_last (l r d : ℕ) : (tangent l r d).2.2 ≤ B := by
  unfold tangent
  apply min_le_left

private lemma costs_spec {l r d : ℕ} (hd : 0 < d) {t x : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : 0 < x) (h : d * x ≤ (1 - t) * l + t * r) :
    (R : ℝ) * Real.log x ≤ (1 - t) * (costs logs l r d).1 + t * (costs logs l r d).2 := by
  have hk := tangent_last l r d
  unfold costs
  rcases hT : tangent l r d with ⟨u, v, k⟩
  rw [hT] at hk
  exact affine_log hd hx ht hu h u v k hk

private noncomputable def logval (x : ℝ) (row : PolyRow) : ℝ :=
  row.1 * Real.log (|value row.2.2 x| / (row.2.1 : ℝ))

private lemma logCosts_spec {a b : ℕ} (hab : a ≤ b) {x t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : S * x = (1 - t) * a + t * b) (ps : List PolyRow)
    (hreg : ∀ row ∈ ps, 0 < row.2.1 ∧ value row.2.2 x ≠ 0) :
    (R : ℝ) * (ps.map (logval x)).sum ≤
      (1 - t) * (logCosts logs ps a b).1 + t * (logCosts logs ps a b).2 := by
  let step (q : ℤ × ℤ) (row : PolyRow) : ℤ × ℤ :=
    let z := polyBox a b row.2.2
    let c := costs logs z.left.natAbs (z.right.natAbs + z.err) (row.2.1 * z.den)
    (q.1 + row.1 * c.1, q.2 + row.1 * c.2)
  have rowBound (row : PolyRow) (h : 0 < row.2.1 ∧ value row.2.2 x ≠ 0) :
      let q := step (0, 0) row
      (R : ℝ) * logval x row ≤ (1 - t) * q.1 + t * q.2 := by
    let z := polyBox a b row.2.2
    obtain ⟨hd, he⟩ := poly_enclosed hab ht hu hx row.2.2
    change (z.den : ℝ) * |value row.2.2 x| ≤ _ at he
    have hp : (0 : ℝ) < row.2.1 := by exact_mod_cast h.1
    have hbound : ((row.2.1 * z.den : ℕ) : ℝ) * (|value row.2.2 x| / row.2.1) ≤
        (1 - t) * z.left.natAbs + t * (z.right.natAbs + z.err : ℕ) := by
      rw [Nat.cast_mul, mul_comm (row.2.1 : ℝ), mul_assoc, mul_div_cancel₀ _ hp.ne']
      exact he
    have hc := costs_spec (Nat.mul_pos h.1 hd) ht hu (div_pos (abs_pos.mpr h.2) hp) hbound
    have hh := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) row.1)
    dsimp only [step, logval]
    simp only [zero_add, Int.cast_mul, Int.cast_natCast]
    dsimp only [z] at hh
    linear_combination hh
  have go (ls : List PolyRow) (q : ℤ × ℤ) (hl : ls ⊆ ps) :
      (R : ℝ) * (ls.map (logval x)).sum + ((1 - t) * q.1 + t * q.2) ≤
      (1 - t) * (ls.foldl step q).1 + t * (ls.foldl step q).2 := by
    induction ls generalizing q with
    | nil => simp
    | cons row ls ih =>
      have h₁ := rowBound row (hreg _ (hl (List.mem_cons_self ..)))
      have h₂ := ih (step q row) (fun _ hm ↦ hl (List.mem_cons_of_mem _ hm))
      dsimp only [step] at h₁ h₂
      simp only [zero_add, Int.cast_add] at h₁ h₂
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      linear_combination h₁ + h₂
  simpa [logCosts, step] using go ps (0, 0) (fun _ h ↦ h)

namespace TraceCertificate2025

private lemma moment_limit : 2 * moment2 gRev ≤ 2700 * W := by decide +kernel

private noncomputable def scalar (x : ℝ) : Prop :=
  (polys.map (logval x)).sum + (evalModes gRev (cayley x 1 (3 / 2))).re +
      169745664000 + 1802035000000 ≤ W * x


private noncomputable def poleRadius (a b : ℕ) : ℝ := (radius a b : ℝ) / (2 * S)

private lemma radius_bounds (a b : ℕ) :
    3 / 2 ≤ poleRadius a b ∧ ∀ y : ℝ, (a : ℝ) / S ≤ y → y ≤ (b : ℝ) / S →
      poleRadius a b ≤ ‖pole y 1 (3 / 2)‖ := by
  let k := max (a - S) (S - b)
  have hl : 3 * S ≤ radius a b := by
    apply Nat.le_sqrt.mpr
    rw [← sq]
    exact Nat.le_add_left _ _
  constructor
  · apply (le_div_iff₀ (by norm_num [S])).mpr
    have h : (3 : ℝ) * S ≤ radius a b := by exact_mod_cast hl
    convert h using 1; ring
  intro y hy hy'
  have hS : (0 : ℝ) < S := by positivity
  have ha := (div_le_iff₀ hS).mp hy
  have hb := (le_div_iff₀ hS).mp hy'
  have hk : (k : ℝ) ≤ |y * S - S| := by
    dsimp [k]; rw [Nat.cast_max]
    apply max_le
    · by_cases h : S ≤ a
      · rw [Nat.cast_sub h]; exact (by linarith : (a : ℝ) - S ≤ y * S - S).trans (le_abs_self _)
      · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    · by_cases h : b ≤ S
      · rw [Nat.cast_sub h]; exact (by linarith : (S : ℝ) - b ≤ -(y * S - S)).trans (neg_le_abs _)
      · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  have h₁ : ((radius a b : ℕ) : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 + (3 * (S : ℝ)) ^ 2 := by
    exact_mod_cast Nat.sqrt_le' ((2 * k) ^ 2 + (3 * S) ^ 2)
  have h₂ := sq_le_sq' ((neg_nonpos.mpr (abs_nonneg _)).trans (Nat.cast_nonneg k)) hk
  rw [sq_abs] at h₂
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he : ‖pole y 1 (3 / 2)‖^2 = (y - 1) ^ 2 + (3 / 2) ^ 2 := by
    rw [Complex.sq_norm]; simp [pole, Complex.normSq_apply]; ring
  rw [he]
  have geom (K Z Y : ℝ) (hZ : Z ^ 2 ≤ (2 * K) ^ 2 + (3 * 16384) ^ 2)
      (hK : K ^ 2 ≤ (Y * 16384 - 16384) ^ 2) : (Z / (2 * 16384)) ^ 2 ≤
        (Y - 1) ^ 2 + (3 / 2) ^ 2 := by
    nlinarith only [hZ, hK]
  exact geom k (radius a b) y h₁ h₂

private lemma passes_imp {x δ rad : ℕ} {c v : ℤ} (hr : 0 < rad) (h : passes x δ rad c v) :
    (c : ℝ) / R + v + 169745664000 + 1802035000000 +
      300 * W * ((3 * (S : ℝ)) / rad) ^ 3 * ((δ : ℝ) / S) ^ 2 ≤ W * ((x : ℝ) / S) := by
  have he := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true h)
  change (↑(300 * (δ : ℤ) ^ 2 * R * W * (3 * (S : ℤ)) ^ 3 : ℤ) : ℝ) ≤
    (↑(((x : ℤ) * R * W * S - (1802035000000 * R + c + (R : ℤ) * (169745664000 +
      v)) * (S : ℤ) ^ 2) * (rad : ℤ) ^ 3 : ℤ) : ℝ) at he
  push_cast at he
  have hr' : (0 : ℝ)<rad := by exact_mod_cast hr
  norm_num only [S, R, W, Nat.cast_ofNat, Int.cast_ofNat] at he ⊢
  field_simp
  linarith only [he]

private lemma one_cell {a b : ℕ} (hab : a < b) {x : ℝ} (ha : a ≤ S * x) (hb : S * x ≤ b)
    (hr : ∀ p ∈ polys, 0 < p.2.1 ∧ value p.2.2 x ≠ 0)
    (hl : passes a (b - a) (radius a b) (logCosts logs polys a b).1 (fourier a))
    (hh : passes b (b - a) (radius a b) (logCosts logs polys a b).2 (fourier b)) : scalar x := by
  let t : ℝ := (S * x - a) / (b - a)
  have hd : (0 : ℝ) < b - a := sub_pos.mpr (by exact_mod_cast hab)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hd.le
  have hu : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hsum : (S : ℝ) * x = (1 - t) * a + t * b := by unfold t; field_simp; ring
  have hx : x = (1 - t) * ((a : ℝ) / S) + t * ((b : ℝ) / S) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← hsum]; simp [S]
  have hlog := logCosts_spec hab.le ht hu hsum polys hr
  have hf := evalModes_upper gRev (l := (a : ℝ) / S) (r := (b : ℝ) / S) (by gcongr) ht hu
    (poleRadius a b) (radius_bounds a b).1 (radius_bounds a b).2
  dsimp only at hf
  rw [← hx] at hf
  have hp := (radius_bounds a b).1
  have hrN : 0 < radius a b := by
    by_contra! he
    rw [poleRadius, Nat.le_zero.mp he] at hp
    norm_num at hp
  have hl' := passes_imp hrN hl
  have hh' := passes_imp hrN hh
  have fL := fourier_sound a
  have fR := fourier_sound b
  let beta := ((3 * (S : ℝ)) / (radius a b)) ^ 3
  let gap := (b : ℝ) / S - a / S
  have he : ((b - a : ℕ) : ℝ) / S = gap := by simp only [Nat.cast_sub hab.le, gap, sub_div]
  rw [he] at hl' hh'
  have hcurv : (moment2 gRev : ℝ) * (3 / (4 * (poleRadius a b) ^ 3)) ≤ 300 * W * beta := by
    have h : (2 : ℝ) * moment2 gRev ≤ 2700 * W := by exact_mod_cast moment_limit
    dsimp only [poleRadius, beta]
    have hp' : (0 : ℝ) < radius a b := by exact_mod_cast hrN
    norm_num only [W, S, Int.cast_ofNat, Nat.cast_ofNat] at h ⊢
    field_simp
    linarith only [h]
  have hc := mul_le_mul_of_nonneg_right hcurv (sq_nonneg gap)
  have hlog' : (polys.map (logval x)).sum ≤ (1 - t) * ((logCosts logs polys a b).1 / R)+
      t * ((logCosts logs polys a b).2 / R) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity : 0 < (R : ℝ))]
    simpa only [mul_comm _ (R : ℝ)] using hlog
  unfold scalar
  calc
    _ ≤ ((1 - t) * ((logCosts logs polys a b).1 / R) + t * ((logCosts logs polys a b).2 / R)) +
        ((1 - t) * fourier a + t * fourier b + 300 * W * beta * gap ^ 2) + 169745664000 +
          1802035000000 := by
      have h1 := mul_le_mul_of_nonneg_left fL (sub_nonneg.mpr hu)
      have h2 := mul_le_mul_of_nonneg_left fR ht
      change _ ≤ _ + _ + (moment2 gRev : ℝ) * (3 / (4 * (poleRadius a b) ^ 3)) * gap ^ 2 at hf
      linarith only [hlog', hf, h1, h2, hc]
    _ ≤ W * ((1 - t) * ((a : ℝ) / S) + t * ((b : ℝ) / S)) := by
      dsimp only [beta]
      linear_combination (1 - t) * hl' + t * hh'
    _ = _ := by rw [← hx]

private def HalfGood (a b : ℕ) := ∀ x : ℝ, a ≤ S * x → S * x < b →
  (∀ p ∈ polys, 0 < p.2.1 ∧ value p.2.2 x ≠ 0) → scalar x

private lemma checked_range {a b : ℕ} (xs : List ℕ)
    (h : check logs polys a (fourier a) xs b) : HalfGood a b := by
  induction xs generalizing a with
  | nil =>
    have hh : a = b := by simpa [check] using h
    subst b
    exact fun x hl hr _ ↦ (hr.not_ge hl).elim
  | cons j js ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hl hr reg
    by_cases he : S * x ≤ j
    · exact one_cell h.1.1.1 hl he reg h.1.1.2 h.1.2
    · exact ih h.2 x (le_of_not_ge he) hr reg

private lemma join_ranges {a b c : ℕ} (h : HalfGood a b) (h' : HalfGood b c) : HalfGood a c := by
  intro x ha hc hr
  rcases lt_or_ge (S * x) (b : ℝ) with hb|hb
  · exact h x ha hb hr
  · exact h' x hb hc hr

end TraceCertificate2025

namespace TraceCertificate2025

private def weightDegree (ps : List PolyRow) : ℕ := (ps.map (fun p ↦ p.1 * p.2.2.length)).sum
private def sizeExp (p : List ℤ) := (p.map Int.natAbs).sum.log2 + 1
private def weightSize (ps : List PolyRow) : ℕ := (ps.map (fun p ↦ p.1 * sizeExp p.2.2)).sum

private lemma tail_data : weightDegree polys ≤ 5000000000000 ∧ weightSize polys ≤ 5000000000000 ∧
    polys.all (fun p ↦ decide ((p.2.2.map Int.natAbs).sum ≤ 2 ^ sizeExp p.2.2)) := by
  decide +kernel

private lemma val_big {x : ℝ} (hx : 1 ≤ x) (cs : List ℤ) :
    |value cs x| ≤ ((cs.map Int.natAbs).sum : ℕ) * x ^ cs.length := by
  suffices aux : ∀ y : ℝ, |cs.foldl (fun v c ↦ x * v + c) y| ≤
      (|y| + ((cs.map Int.natAbs).sum : ℕ)) * x ^ cs.length by simpa [value] using aux 0
  induction cs with
  | nil => simp
  | cons c cs ih =>
    intro y
    apply (ih _).trans
    have hh := abs_add_le (x * y) (c : ℝ)
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hx)] at hh
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs,
      List.length_cons,
      pow_succ]
    rw [show (|y| + (|(c : ℝ)| + ((cs.map Int.natAbs).sum : ℕ))) * (x ^ cs.length * x) =
      (x * |y| + x * (|(c : ℝ)| + ((cs.map Int.natAbs).sum : ℕ))) * x ^ cs.length by ring]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hx) _)
    have h' := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ |(c : ℝ)| +
      ((cs.map Int.natAbs).sum : ℕ))
    linarith only [hh, h']

private lemma tail_logs {x : ℝ} (hx : 1 ≤ x) (reg : ∀ p ∈ polys, 0 < p.2.1 ∧ value p.2.2 x ≠ 0) :
    (polys.map (logval x)).sum ≤ weightSize polys + weightDegree polys * Real.log x := by
  have one (p : PolyRow) (hp : p ∈ polys) : logval x p ≤ p.1 *
      (sizeExp p.2.2 + p.2.2.length * Real.log x) := by
    have he := of_decide_eq_true (List.all_eq_true.mp tail_data.2.2 p hp)
    have hn := (reg p hp).2
    have hd : (1 : ℝ) ≤ p.2.1 := by exact_mod_cast (reg p hp).1
    have hlim : |value p.2.2 x| / (p.2.1 : ℝ) ≤ (2 : ℝ) ^ sizeExp p.2.2 * x ^ p.2.2.length := by
      calc
        _ ≤ |value p.2.2 x| := div_le_self (abs_nonneg _) hd
        _ ≤ _ := (val_big hx _).trans (by gcongr; exact_mod_cast he)
    have hh := Real.log_le_log (div_pos (abs_pos.mpr hn) (zero_lt_one.trans_le hd)) hlim
    rw [Real.log_mul (by positivity) (pow_ne_zero _ (zero_lt_one.trans_le hx).ne'), Real.log_pow,
      Real.log_pow] at hh
    have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hsmall := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (sizeExp p.2.2))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (α := ℝ) p.1)
    linarith only [hh, hsmall]
  have go (ps : List PolyRow) (hs : ps ⊆ polys) : (ps.map (logval x)).sum ≤
      weightSize ps + weightDegree ps * Real.log x := by
    induction ps with
    | nil => simp [weightSize, weightDegree]
    | cons p ps ih =>
      have h₁ := one p (hs (List.mem_cons_self ..))
      have h₂ := ih (fun _ he ↦ hs (List.mem_cons_of_mem _ he))
      simp only [weightSize, weightDegree, List.map_cons, List.sum_cons, Nat.cast_add,
        Nat.cast_mul] at *
      linarith only [h₁, h₂]
  exact go polys fun _ h ↦ h

private lemma tail {x : ℝ} (hx : 32 ≤ x) (reg : ∀ p ∈ polys,
    0 < p.2.1 ∧ value p.2.2 x ≠ 0) : scalar x := by
  have hx1 : 1 ≤ x := by linarith
  have hd : (weightDegree polys : ℝ) ≤ 5000000000000 := by exact_mod_cast tail_data.1
  have hs : (weightSize polys : ℝ) ≤ 5000000000000 := by exact_mod_cast tail_data.2.1
  have h₁ := tail_logs hx1 reg
  have h₂ := fourier_le_mass x
  have h₃ := Real.log_le_sub_one_of_pos (by positivity : 0 < x / 32)
  rw [Real.log_div (by positivity) (by norm_num), show Real.log 32 = 5 * Real.log 2 by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num] at h₃
  have h₄ := mul_le_mul_of_nonneg_right hd (Real.log_nonneg hx1)
  unfold scalar
  norm_num only [W, Int.cast_ofNat]
  linarith only [hs, h₁, h₂, h₃, h₄, Real.log_two_lt_d9, hx]

end TraceCertificate2025

namespace TraceCertificate2025
private theorem panels_sound {a b : ℕ} (p : Panels a b) : HalfGood a b := by
  induction p with
  | block xs ok => exact checked_range xs ok
  | join _ _ h h' => exact join_ranges h h'

private lemma full_scalar {x : ℝ} (hx : 0 ≤ x)
    (reg : ∀ p ∈ polys, 0 < p.2.1 ∧ value p.2.2 x ≠ 0) : scalar x := by
  by_cases h : x < 32
  · have hᵣ := panels_sound (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join (Panels.join panels01 panels02) (Panels.join panels03 panels04))
          (Panels.join (Panels.join panels05 panels06) (Panels.join panels07 panels08)))
        (Panels.join
          (Panels.join (Panels.join panels09 panels10) (Panels.join panels11 panels12))
          (Panels.join (Panels.join panels13 panels14) (Panels.join panels15 panels16))))
      (Panels.join
        (Panels.join
          (Panels.join (Panels.join panels17 panels18) (Panels.join panels19 panels20))
          (Panels.join (Panels.join panels21 panels22) (Panels.join panels23 panels24)))
        (Panels.join
          (Panels.join (Panels.join panels25 panels26) (Panels.join panels27 panels28))
          (Panels.join (Panels.join panels29 panels30) (Panels.join panels31 panels32)))))
    apply hᵣ x (by simpa using (mul_nonneg (by positivity : 0 ≤ (S : ℝ)) hx)) _ reg
    norm_num [S] at *
    linarith
  · exact tail (le_of_not_gt h) reg

end TraceCertificate2025

private theorem momentEnergy {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (s : Finset ℕ) :
    (∑ k ∈ s, r ^ k / k * ‖∑ i, z i ^ k‖ ^ 2) ≤
      ∑ i, ∑ j, -Real.log ‖1 - (r : ℂ) * z i * conj (z j)‖ := by
  have ht (i j : ι) : HasSum (fun k : ℕ ↦ (((r : ℂ) * z i * conj (z j)) ^ k / k).re)
      (-Real.log ‖1 - (r : ℂ) * z i * conj (z j)‖) := by
    have hlt : ‖(r : ℂ) * z i * conj (z j)‖ < 1 := by
      simpa only [norm_mul, norm_conj, hz, mul_one, norm_real, Real.norm_of_nonneg hr] using hr'
    simpa only [reCLM_apply, neg_re, log_re] using reCLM.hasSum (hasSum_taylorSeries_neg_log hlt)
  have hall := hasSum_sum (s := (univ : Finset ι)) fun i _ ↦
    hasSum_sum (s := (univ : Finset ι)) fun j _ ↦ ht i j
  apply sum_le_hasSum (L := .unconditional ℕ) s (fun k _ ↦ by positivity)
  convert hall using 1
  ext k
  have he (i j : ι) : ((r : ℂ) * z i * conj (z j)) ^ k / k =
      (((r ^ k / k : ℝ) : ℂ) * (z i ^ k * conj (z j ^ k))) := by
    push_cast
    rw [mul_pow, mul_pow, map_pow]
    ring
  simp_rw [he, ← re_sum, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, mul_conj]
  simp only [Complex.sq_norm, ← Complex.ofReal_mul, Complex.ofReal_re]

-- No limiting measure is needed: a finite nonnegative discriminant sum suffices.
private lemma energy_of_discriminant {n : ℕ} (x : Fin n → ℝ) (hinj : Function.Injective x)
    (a b : ℝ) (hb : 0 < b) (D : Fin n → ℝ)
    (hD : ∀ i, D i = 2 * Real.log ‖pole (x i) a b‖ - Real.log (2 * b)) (hD0 : ∀ i, -1 ≤ D i)
    (hdisc : 0 ≤ ∑ i, ∑ j, Real.log |x i - x j|) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ks : Finset ℕ) :
    let z := fun i ↦ cayley (x i) a b
    (∑ k ∈ ks, r ^ k / k * ‖∑ i, (z i) ^ k‖ ^ 2) ≤
      n * (∑ i, D i) - n ^ 2 * Real.log r / 2 + n * (1 - Real.log (1 - r)) := by
  let z := fun i ↦ cayley (x i) a b
  have hz (i) : ‖z i‖ = 1 := norm_cayley _ _ _ hb
  have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1.le
  have onePair (i j : Fin n) : -Real.log ‖1 - (r : ℂ) * z i * conj (z j)‖ ≤
      (D i + D j) / 2 - Real.log |x i - x j| - Real.log r / 2 +
        (if i=j then 1 - Real.log (1 - r) else 0) := by
    by_cases he : i=j
    · subst j
      have hu : z i * conj (z i) = 1 := by rw [mul_conj, ← Complex.sq_norm, hz]; simp
      have hd : 1 - (r : ℂ) * z i * conj (z i) = ((1 - r : ℝ) : ℂ) := by rw [mul_assoc, hu]; simp
      rw [hd, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr1.le), ite_eq_left rfl]
      simp only [sub_self, abs_zero, Real.log_zero, sub_zero]
      linarith [hD0 i]
    · rw [ite_eq_right he, add_zero, hD i, hD j]
      have h := pair_log (x i) (x j) a b hb (hinj.ne he) hr
      dsimp only [z]
      linarith
  refine (momentEnergy z hz hr.le hr1 ks).trans ?_
  apply (Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ onePair i j))).trans
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
  linarith only [hdisc]

-- Ordered pairs count every factor of the Vandermonde determinant twice.
private lemma log_discriminant {n : ℕ} (x : Fin n → ℝ)
    (h : 1 ≤ ‖(Matrix.vandermonde (fun i ↦ (x i : ℂ))).det‖) :
    Function.Injective x ∧ 0 ≤ ∑ i, ∑ j, Real.log |x i - x j| := by
  have hne := (norm_pos_iff.mp (zero_lt_one.trans_le h))
  have hc := Matrix.det_vandermonde_ne_zero_iff.mp hne
  have hinj : Function.Injective x := fun i j he ↦ hc (congrArg (fun x : ℝ ↦ (x : ℂ)) he)
  refine ⟨hinj, ?_⟩
  have hlog := Real.log_nonneg h
  rw [Matrix.det_vandermonde] at hlog
  simp_rw [norm_prod] at hlog
  have diff (i j : Fin n) : ‖((x j : ℂ) - (x i : ℂ))‖ = |x j - x i| := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
  simp_rw [diff] at hlog
  have hfac (i j : Fin n) (hj : j ∈ Finset.Ioi i) : |x j - x i| ≠ 0 := by
    exact abs_ne_zero.mpr (sub_ne_zero.mpr (hinj.ne (Finset.mem_Ioi.mp hj).ne'))
  rw [Real.log_prod (fun i _ ↦ Finset.prod_ne_zero_iff.mpr (hfac i))] at hlog
  simp_rw [Real.log_prod (hfac _)] at hlog
  let f (i j : Fin n) := if i<j then Real.log |x j - x i| else 0
  have hsum : 0 ≤ ∑ i, ∑ j, f i j := by
    simpa only [f, ← Finset.sum_filter, Finset.filter_lt_eq_Ioi] using hlog
  have split (i j) : Real.log |x i - x j| = f i j + f j i := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp [f, hij, hij.asymm, abs_sub_comm]
    · simp [f]
    · simp [f, hji, hji.asymm]
  simp_rw [split, Finset.sum_add_distrib]
  have comm := Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin n))) (f := f)
  linarith only [hsum, comm]

open Finset Polynomial Set
open TraceCertificate2025 Complex Finset

private abbrev T : ℕ := 535000000000
private noncomputable abbrev r0 : ℝ := 1 - (1 / 2 ^ 32 : ℝ)
private noncomputable abbrev c0 : ℝ := 999999 / 1000000
private def budget (p : ℕ × Gaussian) : ℕ :=
  let k := p.1
  let m := p.2.1.natAbs ^ 2 + p.2.2.natAbs ^ 2
  (1000000 * k * m + (4 * T * 999999) - 1) / (4 * T * 999999)

private theorem moment_data : ((modes gRev).map Prod.fst).Nodup ∧
    ((modes gRev).all fun p ↦ decide (0 < p.1 ∧ p.1 ≤ 400 ∧
      1000000 * p.1 * (p.2.1.natAbs ^ 2 + p.2.2.natAbs ^ 2) ≤ 4 * T * 999999 * budget p)) ∧
    ((modes gRev).map budget).sum ≤ 169746000000 := by decide +kernel

private lemma single_square (p : ℕ × Gaussian) (hp : p ∈ modes gRev) (s : ℂ) (n : ℕ) :
    -(n : ℝ) ^ 2 * budget p ≤ T * (r0 ^ p.1 / p.1) * ‖s‖ ^ 2 + n * (coeff p.2 * s).re := by
  obtain ⟨hk, h400, hbud⟩ := of_decide_eq_true (List.all_eq_true.mp moment_data.2.1 p hp)
  have hk' : (0 : ℝ) < p.1 := by exact_mod_cast hk
  have hp' : c0 ≤ r0 ^ p.1 := by
    have hh := one_add_mul_sub_le_pow (show - 1 ≤ r0 by norm_num [r0]) p.1
    have h4 : (p.1 : ℝ) ≤ 400 := by exact_mod_cast h400
    norm_num [c0, r0] at hh ⊢
    linarith
  have hb' : (1000000 : ℝ) * p.1 * ((p.2.1.natAbs : ℝ) ^ 2 + (p.2.2.natAbs : ℝ) ^ 2) ≤
      4 * (T : ℝ) * 999999 * budget p := by exact_mod_cast hbud
  have hc : ‖coeff p.2‖ ^ 2 = (p.2.1.natAbs : ℝ) ^ 2 + (p.2.2.natAbs : ℝ) ^ 2 := by
    simp [coeff, Complex.sq_norm, Complex.normSq_apply, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← sq]
  rw [← hc] at hb'
  have lowR : -‖coeff p.2‖ * ‖s‖ ≤ (coeff p.2 * s).re := by
    have h := (abs_le.mp (abs_re_le_norm (coeff p.2 * s))).1
    simpa [norm_mul] using h
  have hr := mul_le_mul_of_nonneg_left lowR (Nat.cast_nonneg n)
  have ht : (0 : ℝ) < T * c0 := by norm_num [T, c0]
  have hd : p.1 * ‖coeff p.2‖ ^ 2 ≤ 4 * (T * c0) * budget p := by
    norm_num only [T, c0, Nat.cast_ofNat] at hb' ⊢
    linarith only [hb']
  have hmain : -(n : ℝ) ^ 2 * budget p ≤ T * (c0 / p.1) * ‖s‖ ^ 2 - n * ‖coeff p.2‖ * ‖s‖ := by
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) ht) hk')
    have hs := sq_nonneg (2 * (T * c0) * ‖s‖ - n * p.1 * ‖coeff p.2‖)
    have hh := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (n : ℝ) ^ 2 * p.1)
    rw [show 4 * (T * c0) * p.1 * (T * (c0 / p.1) * ‖s‖ ^ 2 - n * ‖coeff p.2‖ * ‖s‖) =
      4 * (T * c0) ^ 2 * ‖s‖ ^ 2 - 4 * (T * c0) * p.1 * n * ‖coeff p.2‖ * ‖s‖ by field_simp]
    linear_combination hs + hh
  refine hmain.trans ?_
  have hc' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp' hk'.le) (Nat.cast_nonneg T))
      (sq_nonneg ‖s‖)
  linarith only [hc', hr]

private lemma correction {n : ℕ} (hn : 10 ^ 8 ≤ n) :
    (T : ℝ) * (n ^ 2 * Real.log r0 / 2 - n * (1 - Real.log (1 - r0))) - n ^ 2 * (169746000000 : ℝ) +
      n ^ 2 * (169745664000 : ℝ) ≥ -(n : ℝ) ^ 2 * 5000000 := by
  have h₀ : (-1 : ℝ) / 10 ^ 9 ≤ Real.log r0 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < r0⁻¹ by norm_num [r0])
    rw [Real.log_inv] at hh
    norm_num [r0] at hh ⊢
    linarith
  have h₁ : 1 - Real.log (1 - r0) ≤ 24 := by
    rw [show 1 - r0 = ((2 : ℝ) ^ 32)⁻¹ by norm_num [r0], Real.log_inv, Real.log_pow]
    change 1 - -(32 * Real.log 2) ≤ 24
    linarith [Real.log_two_lt_d9]
  have hh0 := mul_le_mul_of_nonneg_left h₀ (sq_nonneg (n : ℝ))
  have hh1 := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)
  have hn' : (10 : ℝ) ^ 8 ≤ n := by exact_mod_cast hn
  have hlarge := mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) n)
  change 535000000000 * ((n : ℝ) ^ 2 * Real.log r0 / 2 - n * (1 - Real.log (1 - r0))) -
    n ^ 2 * 169746000000 + n ^ 2 * 169745664000 ≥ -(n : ℝ) ^ 2 * 5000000
  linear_combination 267500000000 * hh0 + 535000000000 * hh1 + 128400 * hlarge +
    (9070665 / 2 : ℝ) * (sq_nonneg (n : ℝ))

private noncomputable def Dval (y : ℝ) : ℝ := Real.log (|value [4, -8, 13] y| / 12)

private lemma quad_positive (y : ℝ) : 0 < value [4, -8, 13] y := by
  simp [value]
  nlinarith [sq_nonneg (y - 1)]

private lemma Dval_spec (y : ℝ) :
    Dval y = 2 * Real.log ‖pole y 1 (3 / 2)‖ - Real.log (2 * (3 / 2)) ∧ -1 ≤ Dval y := by
  have hn := norm_pos_iff.mpr (pole_ne y 1 (3 / 2) (by norm_num))
  have he : |value [4, -8, 13] y| / 12 = ‖pole y 1 (3 / 2)‖ ^ 2 / (2 * (3 / 2)) := by
    rw [abs_of_pos (quad_positive _), Complex.sq_norm]
    simp [value, pole, Complex.normSq_apply]
    ring
  have hlo : (3 / 4 : ℝ) ≤ |value [4, -8, 13] y| / 12 := by
    rw [abs_of_pos (quad_positive _)]
    simp [value]
    nlinarith [sq_nonneg (y - 1)]
  constructor
  · unfold Dval
    rw [he, Real.log_div (pow_ne_zero _ hn.ne') (by norm_num), Real.log_pow]; norm_num
  · have h1 := Real.log_le_log (by norm_num : 0 < (3 / 4 : ℝ)) hlo
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0 < ((3 / 4 : ℝ))⁻¹)
    rw [Real.log_inv] at h2
    unfold Dval
    linarith

private lemma fourier_sum_swap {n : ℕ} (z : Fin n → ℂ) :
    ∑ i, (evalModes gRev (z i)).re =
      ((modes gRev).map (fun p ↦ (coeff p.2 * (∑ i, z i ^ p.1)).re)).sum := by
  have gen (ps : List (ℕ × Gaussian)) :
      ∑ i, ((ps.map fun p ↦ coeff p.2 * z i ^ p.1).sum).re =
        (ps.map (fun p ↦ (coeff p.2 * (∑ i, z i ^ p.1)).re)).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, Complex.add_re, sum_add_distrib, ih,
      ← Complex.re_sum, ← mul_sum]
  exact gen (modes gRev)

private lemma energy_payment {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (hdisc : 0 ≤ ∑ i, ∑ j, Real.log |x i - x j|) (hn : 10 ^ 8 ≤ n) :
    -(n : ℝ) * 5000000 ≤ T * (∑ i, Dval (x i)) +
      (∑ i, (evalModes gRev (cayley (x i) 1 (3 / 2))).re) + n * 169745664000 := by
  let z := fun i ↦ cayley (x i) 1 (3 / 2)
  let E := fun k : ℕ ↦ r0 ^ k / k * ‖∑ i, (z i) ^ k‖ ^ 2
  let M := modes gRev
  have hev := energy_of_discriminant x hx 1 (3 / 2) (by norm_num) (fun i ↦ Dval (x i))
    (fun i ↦ (Dval_spec _).1) (fun i ↦ (Dval_spec _).2) hdisc
    (r := r0) (by norm_num [r0]) (by norm_num [r0]) (M.map Prod.fst).toFinset
  change (∑ k ∈ (M.map Prod.fst).toFinset, E k) ≤ _ at hev
  rw [List.sum_toFinset E moment_data.1, List.map_map] at hev
  have go (ps : List (ℕ × Gaussian)) (hs : ps ⊆ M) :
      -(n : ℝ) ^ 2 * (ps.map budget).sum ≤ T * (ps.map (E ∘ Prod.fst)).sum +
      n * (ps.map (fun p ↦ (coeff p.2 * (∑ i, (z i) ^ p.1)).re)).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have h₁ := single_square p (hs (List.mem_cons_self ..)) (∑ i, (z i) ^ p.1) n
      have h₂ := ih (fun _ he ↦ hs (List.mem_cons_of_mem _ he))
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Function.comp_apply, E]
      linear_combination h₁ + h₂
  have hg := go M (fun _ h ↦ h)
  have hc := correction hn
  have hb : ((M.map budget).sum : ℝ) ≤ 169746000000 := by exact_mod_cast moment_data.2.2
  rw [fourier_sum_swap]
  change _ ≤ T * (∑ i, Dval (x i)) + (M.map (fun p ↦ (coeff p.2 * (∑ i, (z i) ^ p.1)).re)).sum + _
  have hnp : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 10 ^ 8) hn
  apply le_of_mul_le_mul_left _ hnp
  linear_combination (T : ℝ) * hev + hg + (n : ℝ) ^ 2 * hb + hc

private def auxes := polys.dropLast
private lemma split_polys : polys = auxes ++ [(T, 12, [4, -8, 13])] := by decide +kernel
private lemma aux_row (p : PolyRow) (hp : p ∈ auxes) :
    p.2.1 = 1 ∧ p.2.2.foldl (fun (v c : ℤ) ↦ -v + c) 0 ≠ 0 := by
  have h : auxes.all fun p ↦ decide (p.2.1 = 1 ∧ p.2.2.foldl (fun (v c : ℤ) ↦ -v + c) 0 ≠ 0) :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private noncomputable def ipoly (p : List ℤ) := p.foldl (fun (v : ℤ[X]) c ↦ X * v + C c) 0

private lemma ipoly_ne_zero (p : PolyRow) (hp : p ∈ auxes) : ipoly p.2.2 ≠ 0 := by
  have he (l : List ℤ) (P : ℤ[X]) : (l.foldl (fun v c ↦ X * v + C c) P).eval (-1) =
      l.foldl (fun v c ↦ -v + c) (P.eval (-1)) := by
    induction l generalizing P with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.foldl_cons, ih, eval_add, eval_mul, eval_X, eval_C, neg_one_mul]
  intro h
  apply (aux_row _ hp).2
  have hh := congrArg (Polynomial.eval (-1)) h
  change Polynomial.eval (-1) (p.2.2.foldl (fun v c ↦ X * v + C c) 0) = _ at hh
  simpa only [he, eval_zero] using hh

private lemma eval_ipoly (p : List ℤ) (z : ℂ) (hz : z.im = 0) :
    aeval z (ipoly p) = (value p z.re : ℂ) := by
  have hh : (z.re : ℂ) = z := Complex.ext rfl hz.symm
  have gen (l : List ℤ) (P : ℤ[X]) (w : ℝ) (hP : aeval z P = (w : ℂ)) :
      aeval z (l.foldl (fun v c ↦ X * v + C c) P) = (l.foldl (fun v c ↦ z.re * v + c) w : ℝ) := by
    induction l generalizing P w with
    | nil => exact hP
    | cons c cs ih => apply ih; simp [hP, hh]
  exact gen p 0 0 (by simp)

private def bad : Set ℂ := {α | IsTotallyPositive α ∧
  ∃ z ∈ conjugates α, ∃ p ∈ auxes, value p.2.2 z.re = 0}

private lemma finite_bad : bad.Finite := by
  classical
  refine (auxes.finite_toSet.biUnion (t := fun p ↦
      ⋃ z ∈ (ipoly p.2.2).rootSet ℂ, (minpoly ℚ z).rootSet ℂ)
    (fun p _ ↦ ((ipoly p.2.2).rootSet_finite ℂ).biUnion (fun z _ ↦
      (minpoly ℚ z).rootSet_finite ℂ))).subset ?_
  rintro α ⟨hα, z, hz, p, hp, hv⟩
  have he : z ∈ (ipoly p.2.2).rootSet ℂ := by
    rw [mem_rootSet_of_ne (ipoly_ne_zero p hp)]
    rw [eval_ipoly _ _ (hα.2 _ hz).1, hv]; simp
  have hi : IsIntegral ℚ α := hα.1.tower_top
  have hm := (minpoly.eq_iff_aeval_minpoly_eq_zero hi).mpr (mem_aroots.mp hz).2
  exact Set.mem_iUnion₂.mpr ⟨p, hp, Set.mem_iUnion₂.mpr ⟨z, he, hm ▸
    (minpoly.monic hi).mem_rootSet.mpr (minpoly.aeval ℚ α)⟩⟩

private lemma sum_logval {α : ℂ} (hα : IsTotallyPositive α) (s : Finset ℂ)
    (hs : s.val = conjugates α) (p : PolyRow) (hp : p ∈ auxes)
    (hv : ∀ z ∈ s, value p.2.2 z.re ≠ 0) : 0 ≤ ∑ z ∈ s, logval z.re p := by
  let f := minpoly ℤ α
  let g := ipoly p.2.2
  let φ := algebraMap ℤ ℂ
  have hm : f.Monic := minpoly.monic hα.1
  have hroots : (f.map φ).roots = s.val := by
    rw [hs, conjugates, aroots, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα.1,
      Polynomial.map_map]
    rfl
  have hres : φ (f.resultant g) = ∏ z ∈ s, (value p.2.2 z.re : ℂ) := by
    rw [← resultant_map_map, ← hm.natDegree_map φ,
      resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
      (hm.map φ).leadingCoeff, one_pow, one_mul, hroots]
    change ∏ z ∈ s, (g.map φ).eval z = _
    apply Finset.prod_congr rfl
    intro z hz
    have hz' : z ∈ conjugates α := hs ▸ (show z ∈ s.val from hz)
    exact (eval_map_algebraMap g z).trans (eval_ipoly p.2.2 z (hα.2 z hz').1)
  have hn : |(f.resultant g : ℝ)| = ∏ z ∈ s, |value p.2.2 z.re| := by
    simpa [φ, Complex.norm_intCast, norm_prod] using congrArg norm hres
  have hne (z : ℂ) (hz : z ∈ s) := abs_ne_zero.mpr (hv z hz)
  have hi : f.resultant g ≠ 0 := by
    intro he
    exact (Finset.prod_ne_zero_iff.mpr hne) (hn.symm.trans (by rw [he]; simp))
  simp only [logval, (aux_row _ hp).1, Nat.cast_one, div_one, ← Finset.mul_sum,
      ← Real.log_prod hne, ← hn]
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Int.one_le_abs hi))

private lemma large_trace {α : ℂ} (hα : IsTotallyPositive α) (hn : 10 ^ 8 ≤ degree α)
    (hgood : α ∉ bad) : 180203 / 100000 ≤ absoluteTrace α := by
  classical
  let n := degree α
  have hn' : (0 : ℝ) < n := by exact_mod_cast degree_pos_of_isIntegral_int hα.1
  obtain ⟨x, hx, hm, hall, hsum, hdet⟩ := exists_conjugates_vandermonde hα
  obtain ⟨hinj, hdisc⟩ := log_discriminant x hdet
  have pay := energy_payment x hinj hdisc hn
  let z := fun i ↦ cayley (x i) 1 (3 / 2)
  let s : Finset ℂ := ⟨conjugates α, Polynomial.nodup_roots (minpoly.irreducible
      (show IsIntegral ℚ α from hα.1.tower_top)).separable.map⟩
  have haux (w : ℂ) (hw : w ∈ conjugates α) (p : PolyRow) (hp : p ∈ auxes) : value p.2.2 w.re ≠ 0 :=
    fun h ↦ hgood ⟨hα, w, hw, p, hp, h⟩
  have regular (i : Fin n) (p : PolyRow) (hp : p ∈ polys) : 0 < p.2.1 ∧ value p.2.2 (x i) ≠ 0 := by
    rw [split_polys, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp|rfl
    · exact ⟨by rw [(aux_row _ hp).1]; decide, haux _ (hm i) p hp⟩
    · exact ⟨by decide, (quad_positive _).ne'⟩
  have ha (p : PolyRow) (hp : p ∈ auxes) : 0 ≤ ∑ i, logval (x i) p := by
    rw [hall (fun y ↦ logval y p)]
    change 0 ≤ (s.val.map (fun w ↦ logval w.re p)).sum
    rw [← Finset.sum_eq_multiset_sum]
    exact sum_logval hα s rfl p hp (fun w hw ↦ haux w hw p hp)
  have has (ps : List PolyRow) (hp : ps ⊆ auxes) :
      0 ≤ ∑ i, (ps.map (logval (x i))).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      exact add_nonneg (ha p (hp (List.mem_cons_self ..))) (ih (fun _ h ↦ hp
        (List.mem_cons_of_mem _ h)))
  have hpos := has auxes fun _ h ↦ h
  have hpoint (i : Fin n) : (auxes.map (logval (x i))).sum + T * Dval (x i) +
      (evalModes gRev (z i)).re + 169745664000 + 1802035000000 ≤ W * x i := by
    have hh := full_scalar (hx i).le (regular i)
    unfold scalar at hh
    rw [split_polys, List.map_append, List.sum_append] at hh
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, logval, Dval, z,
      Nat.cast_ofNat] using hh
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hpoint i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at ht
  change - (n : ℝ) * 5000000 ≤ T * (∑ i, Dval (x i)) + (∑ i,
      (evalModes gRev (z i)).re) + n * 169745664000 at pay
  change 180203 / 100000 ≤ (trace α).re / n
  apply (le_div_iff₀ hn').mpr
  rw [← hsum]
  change _ + _ + _ + (n : ℝ) * 169745664000 + n * 1802035000000 ≤ W * (∑ i, x i) at ht
  change _ ≤ (1000000000000 : ℝ) * (∑ i, x i) at ht
  linear_combination (ht + pay + hpos) / 1000000000000

private lemma admissible_oss : IsAdmissible (180203 / 100000) := by
  have hpos : (0 : ℝ) < 180203 / 100000 := by norm_num
  refine ⟨hpos.le, ((finite_of_bounded_degree_trace (10 ^ 8) hpos).union finite_bad).subset ?_⟩
  rintro α ⟨hα, ht⟩
  by_cases hb : α ∈ bad
  · exact Or.inr hb
  · refine Or.inl ⟨hα, ht,?_⟩
    by_contra! hdeg
    exact ht.not_ge (large_trace hα hdeg.le hb)

/-- **Orloski–Sardari–Smith lower bound for the Schur–Siegel–Smyth constant.** The
Schur–Siegel–Smyth trace constant $C_{86}$, an extended real number, satisfies
$1.80203 \le C_{86}$.

Source: Orloski--Sardari--Smith (2025), best known lower bound
`1.80203 ≤ C₈₆`. -/
public theorem orloskiSardariSmith2025LowerBound_wanted :
    ((180203 / 100000 : ℝ) : EReal) ≤ schurSiegelSmythConstant :=
  coe_le_schurSiegelSmythConstant admissible_oss

end MathlibExt.NumberTheory.SchurSiegelSmyth
