/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosMinimumOverlapConstant
import MathlibExt.NumberTheory.ErdosMinimumOverlapMoser
import MathlibExt.Analysis.Convex.HermiteHadamard
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# White's lower bound for the minimum-overlap constant

The continuous Erdős minimum-overlap constant is at least $379005/1000000$.

## References

* [E. P. White, *Erdős' minimum overlap problem* (Theorem 1)][white2022minimumoverlap].
* [L. Eriksson, *Breaking the 0.3805 Barrier on Erdős's Minimum Overlap Problem via Two-Certificate
  Continuous Fourier–Variance SOCP Duality* (§4 and Appendix A, Tables 2–3)][eriksson2026fourier].
* [teorth/optimizationproblems, *Optimization Constants in Mathematics* (Constant 1b,
  revision `2c1968cd`)][optimizationconstants1b] (not read; unverified).
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped Real

namespace MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted

/-- **White's lower bound for the minimum-overlap constant (statement).** The statement that the
continuous Erdős minimum-overlap constant $C_{1b}$ satisfies $0.379005 \le C_{1b}$, where
$0.379005$ is the exact rational number $379005/1000000$.

Source: White 2022; Optimization Problems, Constant 1b. -/
def lowerBound_W2022 : Prop := (379005 : ℝ) / 1000000 ≤ C₁ᵦ

namespace White

open Complex Moser

-- Fixed-point complex arithmetic for a single mesh step. The error is measured in ℂ.
private abbrev scale : ℤ := 1000000000

private abbrev FixedComplex := ℤ × ℤ

private def mulQ (v r : FixedComplex) : FixedComplex :=
  ((v.1 * r.1 - v.2 * r.2) / scale, (v.1 * r.2 + v.2 * r.1) / scale)

private noncomputable def toComplex (v : FixedComplex) : ℂ := ⟨v.1 / (scale : ℝ), v.2 / (scale : ℝ)⟩

private lemma floorError (u : ℤ) :
    |((u / scale : ℤ) : ℝ) / scale - (u : ℝ) / scale ^ 2| ≤ 1 / scale := by
  have he : ((u % scale : ℤ) : ℝ) + 1000000000 * (u / scale : ℤ) = u := by
    exact_mod_cast Int.emod_add_mul_ediv u scale
  have hl : 0 ≤ ((u % scale : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg u (by decide : scale ≠ 0)
  have hu : ((u % scale : ℤ) : ℝ) < (1000000000 : ℝ) := by
    exact_mod_cast Int.emod_lt_of_pos u (by decide : 0 < scale)
  rw [show (scale : ℝ) = 1000000000 by norm_num [scale], show (1000000000 : ℝ) ^ 2 =
    1000000000000000000 by norm_num]
  rw [abs_le]; constructor <;> linarith only [hl, hu, he]

private lemma mulError (v r : FixedComplex) :
    ‖toComplex (mulQ v r) - toComplex v * toComplex r‖ ≤ 2 / (scale : ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have ha := floorError (v.1 * r.1 - v.2 * r.2)
  have hb := floorError (v.1 * r.2 + v.2 * r.1)
  push_cast at ha hb
  simp only [toComplex, mulQ, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rw [show (v.1 : ℝ) / scale * (r.1 / scale) - (v.2 : ℝ) / scale * (r.2 / scale) = (v.1 * r.1 -
    v.2 * r.2 : ℝ) / scale ^ 2 by ring,
    show (v.1 : ℝ) / scale * (r.2 / scale) + (v.2 : ℝ) / scale * (r.1 / scale) = (v.1 * r.2 +
      v.2 * r.1 : ℝ) / scale ^ 2 by ring]
  linarith only [ha, hb]

private def powers (r : FixedComplex) : ℕ → FixedComplex
  | 0 => (scale, 0)
  | k + 1 => mulQ (powers r k) r

private noncomputable def phase (t : ℝ) := Complex.exp (t * Complex.I)

private lemma phaseAdd (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

private lemma powersError (r : FixedComplex) (a : ℝ) (h : ‖toComplex r - phase a‖ ≤ 1 / 10000000)
    (hn : ‖toComplex r‖ ≤ 1) (k : ℕ) :
    ‖toComplex (powers r k) - phase (k * a)‖ ≤ k * (1 / 10000000 + 2 / (scale : ℝ)) := by
  induction k with
  | zero => norm_num [powers, toComplex, scale, phase, Complex.ext_iff]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, phaseAdd, powers]
    have he : toComplex (mulQ (powers r k) r) - phase ((k : ℝ) * a) * phase a =
        (toComplex (mulQ (powers r k) r) - toComplex (powers r k) * toComplex r) +
        (toComplex (powers r k) - phase ((k : ℝ) * a)) * toComplex r + phase ((k : ℝ) * a) *
          (toComplex r - phase a) := by ring
    rw [he]
    have hr := mul_le_mul_of_nonneg_left hn (norm_nonneg (toComplex (powers r k) -
      phase ((k : ℝ) * a)))
    have hh : ‖phase ((k : ℝ) * a)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    calc
      _ ≤ ‖toComplex (mulQ (powers r k) r) - toComplex (powers r k) * toComplex r‖ +
          ‖(toComplex (powers r k) - phase ((k : ℝ) * a)) * toComplex r‖ + ‖phase ((k : ℝ) * a) *
            (toComplex r - phase a)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by
        rw [Complex.norm_mul, Complex.norm_mul, hh, one_mul]
        linarith only [h, hr, ih, mulError (powers r k) r]

private noncomputable def cosTaylor (t : ℝ) := 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720

private noncomputable def sinTaylor (t : ℝ) := t - t ^ 3 / 6 + t ^ 5 / 120

private theorem stepError {a : ℝ} {r : FixedComplex} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : |(toComplex r).re - cosTaylor a| + |(toComplex r).im - sinTaylor a| + a ^ 7 * (8 /
      (5040 * 7)) ≤ 1 / 10000000) :
    ‖toComplex r - phase a‖ ≤ 1 / 10000000 := by
  let taylorApprox : ℂ := ⟨cosTaylor a, sinTaylor a⟩
  have hp : (∑ m ∈ range 7, ((a : ℂ) * I) ^ m / m.factorial) = taylorApprox := by
    apply Complex.ext <;> norm_num [taylorApprox, cosTaylor, sinTaylor, sum_range_succ,
      Nat.factorial, Complex.ext_iff, pow_succ,
      Complex.mul_re, Complex.mul_im] <;> ring
  have he : ‖((a : ℂ) * I)‖ = a := by
    rw [Complex.norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_nonneg ha,
      mul_one]
  have hh := Complex.exp_bound (x := (a : ℂ) * I) (he.trans_le ha') (n := 7) (by decide)
  rw [hp, he] at hh
  norm_num only [Nat.factorial, Nat.reduceMul, Nat.cast_ofNat, Nat.reduceAdd, Nat.cast_one,
    Nat.cast_succ] at hh
  have hrt := Complex.norm_le_abs_re_add_abs_im (toComplex r - taylorApprox)
  rw [show toComplex r - phase a = (toComplex r - taylorApprox) + (taylorApprox - phase a) by abel]
  apply (norm_add_le _ _).trans
  rw [norm_sub_rev taylorApprox (phase a)]
  change ‖phase a - taylorApprox‖ ≤ _ at hh
  simp only [Complex.sub_re, Complex.sub_im] at hrt
  change ‖toComplex r - taylorApprox‖ ≤ |(toComplex r).re - cosTaylor a| + |(toComplex r).im -
    sinTaylor a| at hrt
  linarith only [h, hh, hrt]

-- The six cosine frequencies and the sine frequency are scaled by 10000.
-- The last approximates π on the mesh; the moment identity uses π itself.
private def frequencyNum : Fin 7 → ℤ := ![59300, 84500, 123600, 156500, 194800, 269500, 31416]

private def rotation : Fin 7 → FixedComplex := ![(998927044, 46311554), (997821759, 65967685),
  (995341463, 96412506), (992534865, 121961230), (988441816, 151600710),
  (977916766, 208994732), (999698817, 24541285)]

private noncomputable def frequency (j : Fin 7) := (frequencyNum j : ℝ) / 10000

private def wave (j : Fin 7) (k : ℕ) := powers (rotation j) k

private def sincLimitNum : Fin 6 → ℤ := ![584, 980, 166, 38, 303, 360]

private lemma allSteps (j : Fin 7) :
    ‖toComplex (rotation j) - phase (frequency j / 128)‖ ≤ 1 / 10000000 := by
  apply stepError <;> fin_cases j <;> norm_num [frequency, frequencyNum, rotation, cosTaylor,
    sinTaylor, toComplex, scale]

private lemma allNonexp (j : Fin 7) : ‖toComplex (rotation j)‖ ≤ 1 := by
  rw [Complex.norm_def, Real.sqrt_le_iff]
  fin_cases j <;> norm_num [Complex.normSq_apply, toComplex, rotation, scale]

private lemma gridError (j : Fin 7) (k : ℕ) (hk : k ≤ 256) :
    ‖toComplex (wave j k) - phase (frequency j * (k / 128))‖ ≤ 1 / 35000 := by
  have h := powersError _ _ (allSteps j) (allNonexp j) k
  rw [show (k : ℝ) * (frequency j / 128) = frequency j * (k / 128) by ring] at h
  apply h.trans
  have hk' : (k : ℝ) ≤ 256 := by exact_mod_cast hk
  norm_num [scale]; linarith

private lemma sincBounds (j : Fin 6) :
    |Real.sin (frequency j.castSucc) / frequency j.castSucc| ≤ sincLimitNum j / 10000 := by
  have he := (Complex.abs_im_le_norm _).trans (gridError j.castSucc 128 (by decide))
  norm_num [phase, Complex.sub_im, Complex.exp_ofReal_mul_I_im, toComplex, scale] at he
  have hw : 0 < frequency j.castSucc := by
    fin_cases j <;> norm_num [frequency, frequencyNum, Fin.castSucc]
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have hv : |((wave j.castSucc 128).2 : ℝ) / 1000000000| + 1 / 35000 ≤
      sincLimitNum j / 10000 * frequency j.castSucc := by
    have hi : 35000 * |(wave j.castSucc 128).2| + 1000000000 ≤
        350000 * sincLimitNum j * frequencyNum j.castSucc := by fin_cases j <;> decide +kernel
    have hr : 35000 * |((wave j.castSucc 128).2 : ℝ)| + 1000000000 ≤
        350000 * (sincLimitNum j : ℝ) * frequencyNum j.castSucc := by exact_mod_cast hi
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
    unfold frequency
    linarith only [hr]
  have ht := abs_sub_le (Real.sin (frequency j.castSucc)) (((wave j.castSucc 128).2 : ℝ) /
    1000000000) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ht
  linarith only [ht, hv, he]

-- Rows correspond to absolute overlap mean in [0, 1/20], [1/20, 1/5], and [1/5, 2].
-- All coefficients have a common factor 10000 relative to a unit-area test.
private def constCoeff : Fin 3 → ℤ := ![6061, 6000, 5018]

private def linearCoeff : Fin 3 → ℤ := ![0, 410, 2672]

private def quadCoeff : Fin 3 → ℤ := ![-3342, -3281, -2429]

private def sineCoeff : Fin 3 → ℤ := ![0, 684, 3247]

private def cosCoeff : Fin 3 → Fin 6 → ℤ :=
  ![![3841, 1778, 197, 135, 77, 33], ![3700, 1856, 66, 181, 0, 0], ![0, 0, 0, 0, 0, 0]]

private def gridDenom : ℤ := scale * 128 ^ 2

private def evenI (r : Fin 3) (k : ℕ) : ℤ :=
  scale * (128 ^ 2 * constCoeff r + (k : ℤ) ^ 2 * quadCoeff r) - 128 ^ 2 * ∑ j : Fin 6,
    cosCoeff r j * (wave j.castSucc k).1

private def oddI (r : Fin 3) (k : ℕ) : ℤ :=
  scale * 128 * k * linearCoeff r + 128 ^ 2 * sineCoeff r * (wave 6 k).2

-- At each nonnegative mesh point add the two reflected positive parts.
private def pairI (r : Fin 3) (k : ℕ) : ℤ :=
  max 0 (evenI r k + oddI r k) + max 0 (evenI r k - oddI r k)

private def gridTotal (r : Fin 3) : ℤ := ∑ k ∈ range 256, (pairI r k + pairI r (k + 1))

private theorem checkedTotal (r : Fin 3) : gridTotal r ≤ 10000 * 256 * gridDenom := by
  fin_cases r <;> decide +kernel

private noncomputable def evenPart (r : Fin 3) (x : ℝ) : ℝ :=
  constCoeff r + quadCoeff r * x ^ 2 -
    ∑ j : Fin 6, (cosCoeff r j : ℝ) * Real.cos (frequency j.castSucc * x)

private noncomputable def oddPart (r : Fin 3) (x : ℝ) : ℝ :=
  linearCoeff r * x + sineCoeff r * Real.sin (Real.pi * x)

private noncomputable def weight (r : Fin 3) (x : ℝ) : ℝ := evenPart r x + oddPart r x

private lemma gridCos (j : Fin 6) {k : ℕ} (hk : k ≤ 256) :
    |Real.cos (frequency j.castSucc * (k / 128)) - (wave j.castSucc k).1 / (scale : ℝ)| ≤
      1 / 35000 := by
  rw [abs_sub_comm]
  simpa only [toComplex, phase, Complex.sub_re, Complex.exp_ofReal_mul_I_re] using
    (Complex.abs_re_le_norm _).trans (gridError j.castSucc k hk)

private lemma gridSin {k : ℕ} (hk : k ≤ 256) :
    |Real.sin (Real.pi * (k / 128)) - (wave 6 k).2 / (scale : ℝ)| ≤ 1 / 20000 := by
  have h₁ : |Real.sin (frequency 6 * (k / 128)) - (wave 6 k).2 / (scale : ℝ)| ≤ 1 / 35000 := by
    rw [abs_sub_comm]
    simpa only [toComplex, phase, Complex.sub_im, Complex.exp_ofReal_mul_I_im] using
      (Complex.abs_im_le_norm _).trans (gridError 6 k hk)
  have h₂ := Real.abs_sin_sub_sin_le (Real.pi * ((k : ℝ) / 128)) (frequency 6 * (k / 128))
  rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / 128)] at h₂
  have h₃ : |Real.pi - frequency 6| ≤ 1 / 100000 := by
    rw [abs_le]
    norm_num [frequency, frequencyNum]; constructor <;> linarith [Real.pi_lt_d6, Real.pi_gt_d6]
  have hk' : (k : ℝ) ≤ 256 := by exact_mod_cast hk
  have h₄ := mul_le_mul_of_nonneg_right h₃ (show (0 : ℝ) ≤ k / 128 by positivity)
  have h₅ := abs_sub_le (Real.sin (Real.pi * (k / 128))) (Real.sin (frequency 6 * (k / 128)))
    ((wave 6 k).2 / (scale : ℝ))
  linarith only [h₁, h₂, h₄, h₅, hk']

-- Adding a quadratic makes the clipped weight convex, even at a zero of the weight.
private theorem trapClip {F : ℝ → ℝ} {C a b : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hf : Continuous F) (hc : ConvexOn ℝ univ (fun x => F x + C * x ^ 2)) :
    (∫ x in a..b, max 0 (F x)) ≤
      (b - a) * (max 0 (F a) + max 0 (F b)) / 2 + C * (b - a) ^ 3 / 6 := by
  have h₀ : ConvexOn ℝ univ (fun x : ℝ => C * x ^ 2) :=
    (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).smul hC
  have h₁ : ConvexOn ℝ univ (fun x => max 0 (F x) + C * x ^ 2) := by
    convert h₀.sup hc using 1
    funext x
    change max 0 (F x) + _ = max _ _
    rcases le_total 0 (F x) with h | h <;> simp [max_def] <;> split_ifs <;> linarith
  have h := (MetaMathlibExt.hermite_hadamard hab (h₁.subset (subset_univ _) (convex_Icc ..))).2
  rw [intervalIntegral.integral_add ((continuous_const.max hf).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => C * x ^ 2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow] at h
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (sub_pos.mpr hab)] at h
  nlinarith only [h]

private theorem trapSum {F : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : Continuous F)
    (hc : ConvexOn ℝ univ (fun x => F x + C * x ^ 2)) (a : ℝ) (N : ℕ) {d : ℝ} (hd : 0 < d) :
    (∫ x in a..(a + N * d), max 0 (F x)) ≤
      ∑ k ∈ range N, (d * (max 0 (F (a + k * d)) + max 0 (F (a + (k + 1) * d))) / 2 +
        C * d ^ 3 / 6) := by
  let p (k : ℕ) : ℝ := a + k * d
  have ht := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := N)
    (f := fun x => max 0 (F x)) (μ := volume)
    (fun i _ => (continuous_const.max hf).intervalIntegrable _ _)
  change (∫ x in a..p N, _) ≤ _
  rw [show p 0 = a by simp [p]] at ht
  rw [← ht]
  refine sum_le_sum fun k _ => ?_
  have hk : p (k + 1) - p k = d := by dsimp [p]; push_cast; ring
  have hh := trapClip (a := p k) (b := p (k + 1)) (by linarith only [hk, hd]) hC hf hc
  rw [hk] at hh
  simpa only [p, Nat.cast_add_one] using hh

private theorem nonnegB (r : Fin 3) (j : Fin 6) : 0 ≤ cosCoeff r j := by
  fin_cases r <;> fin_cases j <;> decide

private theorem nonnegS (r : Fin 3) : 0 ≤ sineCoeff r := by fin_cases r <;> decide

private theorem budgetB (r : Fin 3) : (∑ j : Fin 6, cosCoeff r j) + sineCoeff r ≤ 10000 := by
  fin_cases r <;> decide

private theorem evenGap (r : Fin 3) {k : ℕ} (hk : k ≤ 256) :
    |evenPart r (k / 128) - evenI r k / (gridDenom : ℝ)| ≤ (∑ j : Fin 6,
      (cosCoeff r j : ℝ)) / 20000 := by
  have hval : evenPart r (k / 128) - evenI r k / (gridDenom : ℝ) =
      ∑ j : Fin 6, (cosCoeff r j : ℝ) * ((wave j.castSucc k).1 / (scale : ℝ) - Real.cos (frequency
        j.castSucc * (k / 128))) := by
    simp only [evenPart, evenI, gridDenom, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_sum,
      Int.cast_add, Int.cast_natCast,
      Int.cast_ofNat, mul_sub, sum_sub_distrib]
    simp only [← mul_div_assoc, ← sum_div]
    ring
  rw [hval]
  apply (abs_sum_le_sum_abs ..).trans
  rw [sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_of_nonneg (by exact_mod_cast nonnegB r j : (0 : ℝ) ≤ cosCoeff r j), abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (gridCos j hk) (by exact_mod_cast nonnegB r j)).trans (by
    have h : (0 : ℝ) ≤ cosCoeff r j := by exact_mod_cast nonnegB r j
    linarith)

private theorem oddGap (r : Fin 3) {k : ℕ} (hk : k ≤ 256) :
    |oddPart r (k / 128) - oddI r k / (gridDenom : ℝ)| ≤ (sineCoeff r : ℝ) / 20000 := by
  have h : oddPart r (k / 128) - oddI r k / (gridDenom : ℝ) = (sineCoeff r : ℝ) *
      (Real.sin (Real.pi * (k / 128)) - (wave 6 k).2 / (scale : ℝ)) := by
    unfold oddPart oddI gridDenom; push_cast; norm_num [scale]; ring
  rw [h, abs_mul, abs_of_nonneg (by exact_mod_cast nonnegS r : (0 : ℝ) ≤ sineCoeff r)]
  linarith only [mul_le_mul_of_nonneg_left (gridSin hk) (by exact_mod_cast nonnegS r : (0 : ℝ) ≤
    sineCoeff r)]

private def both (F : ℝ → ℝ) (t : ℝ) := max 0 (F t) + max 0 (F (-t))

private lemma evenNeg (r : Fin 3) (x : ℝ) : evenPart r (-x) = evenPart r x := by
  simp [evenPart, mul_neg]

private lemma oddNeg (r : Fin 3) (x : ℝ) : oddPart r (-x) = -oddPart r x := by
  simp [oddPart, mul_neg, add_comm]

private lemma nodesUpper (r : Fin 3) {k : ℕ} (hk : k ≤ 256) :
    both (weight r) (k / 128) ≤ (pairI r k : ℝ) / gridDenom + 1 := by
  have he := abs_le.mp (evenGap r hk)
  have ho := abs_le.mp (oddGap r hk)
  have hb : (∑ j : Fin 6, (cosCoeff r j : ℝ)) + sineCoeff r ≤ 10000 := by exact_mod_cast budgetB r
  have hp : 0 < (gridDenom : ℝ) := by norm_num [gridDenom, scale]
  simp only [both, weight, evenNeg, oddNeg, pairI, Int.cast_add, Int.cast_max, Int.cast_zero,
    Int.cast_sub]
  rw [add_div, ← max_div_div_right hp.le, ← max_div_div_right hp.le]
  simp only [zero_div, add_div, sub_div]
  have clip {u v : ℝ} (hu : u ≤ v + 1 / 2) : max 0 u ≤ max 0 v + 1 / 2 := by
    apply max_le
    · linarith [le_max_left 0 v]
    · linarith [le_max_right 0 v]
  apply (add_le_add (clip (v := evenI r k / (gridDenom : ℝ) + oddI r k / (gridDenom : ℝ)) ?_)
    (clip (v := evenI r k / (gridDenom : ℝ) - oddI r k / (gridDenom : ℝ)) ?_)).trans (by linarith)
  · linarith only [he.2, ho.2, hb]
  · linarith only [he.2, ho.1, hb]

private lemma contW (r : Fin 3) : Continuous (weight r) := by
  unfold weight evenPart oddPart; fun_prop

-- A single quadratic correction bounds the curvature of all three test functions.
private lemma corrected (r : Fin 3) : ConvexOn ℝ univ (fun x => weight r x + 300000 * x ^ 2) := by
  let b (j : Fin 6) : ℝ := cosCoeff r j
  let w (j : Fin 6) : ℝ := frequency j.castSucc
  let p := Real.pi
  let c : ℝ := quadCoeff r + 300000
  let s : ℝ := sineCoeff r
  let F' (x : ℝ) := (2 * c) * x + linearCoeff r + s * p * Real.cos (p * x) + ∑ j : Fin 6,
    b j * w j * Real.sin (w j * x)
  let F'' (x : ℝ) := 2 * c - (s * p ^ 2) * Real.sin (p * x) + ∑ j : Fin 6,
    b j * (w j) ^ 2 * Real.cos (w j * x)
  have der (x : ℝ) : HasDerivAt (fun y => weight r y + 300000 * y ^ 2) (F' x) x := by
    have hsum := HasDerivAt.fun_sum (u := univ) fun (j : Fin 6) _ =>
      (hasDerivAt_const_mul (x := x) (w j)).cos.const_mul (b j)
    have hpow := hasDerivAt_pow 2 x
    have he := (((hasDerivAt_const x (constCoeff r : ℝ)).add (hpow.const_mul (quadCoeff r : ℝ))).sub
      hsum).add
      (((hasDerivAt_id' x).const_mul (linearCoeff r : ℝ)).add
        ((hasDerivAt_const_mul (x := x) p).sin.const_mul s))
    convert he.add (hpow.const_mul 300000) using 1 <;> try rfl
    dsimp [F', c]
    simp only [mul_neg, Finset.sum_neg_distrib, neg_mul, sub_neg_eq_add, mul_one, pow_one]
    have H : (∑ j : Fin 6, b j * (Real.sin (w j * x) * w j)) = ∑ j :
        Fin 6, b j * w j * Real.sin (w j * x) := by
      apply sum_congr rfl; intros; ring
    simp only [H]; ring
  have der' (x : ℝ) : HasDerivAt F' (F'' x) x := by
    have hsum := HasDerivAt.fun_sum (u := univ) fun (j : Fin 6) _ =>
      (hasDerivAt_const_mul (x := x) (w j)).sin.const_mul (b j * w j)
    have he := ((((hasDerivAt_id' x).const_mul (2 * c)).add_const (linearCoeff r : ℝ)).add
      ((hasDerivAt_const_mul (x := x) p).cos.const_mul (s * p))).add hsum
    convert he using 1
    dsimp [F'']
    have H : (∑ j : Fin 6, b j * w j * (Real.cos (w j * x) * w j)) = ∑ j :
        Fin 6, b j * (w j) ^ 2 * Real.cos (w j * x) := by
      apply sum_congr rfl; intros; ring
    simp only [H]; ring
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ ((contW r).add (by fun_prop)).continuousOn
    (fun x _ => (der x).hasDerivWithinAt) (fun x _ => (der' x).hasDerivWithinAt) ?_
  intro x _
  have hs : 0 ≤ s := by dsimp [s]; exact_mod_cast (show 0 ≤ sineCoeff r by fin_cases r <;> decide)
  have hw (j : Fin 6) : 0 ≤ b j * (w j) ^ 2 := by
    have hb : 0 ≤ b j := by
      dsimp [b]; exact_mod_cast (show 0 ≤ cosCoeff r j by fin_cases r <;> fin_cases j <;> decide)
    positivity
  have hsum := sum_le_sum (s := univ) fun (j : Fin 6) _ =>
    mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (w j * x)) (hw j)
  simp only [mul_neg, mul_one, sum_neg_distrib] at hsum
  have hsin := mul_le_mul_of_nonneg_left (Real.sin_le_one (p * x)) (mul_nonneg hs (sq_nonneg p))
  have hpi : p ^ 2 ≤ (16 : ℝ) := by
    dsimp [p]
    exact (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2).trans_eq (by norm_num)
  have hbudget : (∑ j : Fin 6, b j * (w j) ^ 2) + s * 16 ≤ 2 * c := by
    fin_cases r <;> norm_num [b, w, s, c, cosCoeff, frequency, frequencyNum, sineCoeff, quadCoeff,
      Fin.sum_univ_succ, Fin.castSucc]
  dsimp only [F'']
  linarith only [hsum, hsin, hbudget, mul_le_mul_of_nonneg_left hpi hs]

private lemma areaUpper (r : Fin 3) : (∫ x in (-2 : ℝ)..2, max 0 (weight r x)) ≤ 10016 := by
  let F := weight r
  let G := fun x => F (-x)
  have hf : Continuous F := contW r
  have hg : Continuous G := hf.comp continuous_neg
  have cF := corrected r
  have cG : ConvexOn ℝ univ (fun x => G x + 300000 * x ^ 2) := by
    have hh := cF.comp_linearMap (-(LinearMap.id (R := ℝ) (M := ℝ)))
    simpa [G, F, Function.comp_def] using hh
  let d := (1 / 128 : ℝ)
  have hd : 0 < d := by norm_num [d]
  have hF := trapSum (by norm_num : (0 : ℝ) ≤ 300000) hf cF 0 256 hd
  have hG := trapSum (by norm_num : (0 : ℝ) ≤ 300000) hg cG 0 256 hd
  have hp : (∫ x in (0 : ℝ)..2, max 0 (G x)) = ∫ x in (-2 : ℝ)..0, max 0 (F x) := by
    simpa only [neg_zero] using
      intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2) (fun x => max 0 (F x))
  norm_num only [Nat.cast_ofNat, zero_add] at hF hG
  rw [hp] at hG
  have hc := add_le_add hG hF
  rw [intervalIntegral.integral_add_adjacent_intervals
    ((continuous_const.max hf).intervalIntegrable _ _)
    ((continuous_const.max hf).intervalIntegrable _ _), ← sum_add_distrib] at hc
  apply hc.trans
  let term (k : ℕ) : ℝ := (pairI r k + pairI r (k + 1) : ℤ) / (256 * gridDenom : ℝ) + 1 / 128 +
    100000 * d ^ 3
  apply le_trans (b := ∑ k ∈ range 256, term k)
  · apply sum_le_sum
    intro k hk
    have hk' : k < 256 := mem_range.mp hk
    have hh₀ := nodesUpper r (k := k) (by omega)
    have hh₁ := nodesUpper r (k := k + 1) (by omega)
    dsimp only [both] at hh₀ hh₁
    rw [Nat.cast_add_one] at hh₁
    dsimp only [term, F, G, d] at *
    push_cast
    rw [show (gridDenom : ℝ) = 16384000000000 by norm_num [gridDenom, scale]] at *
    simp only [mul_one_div]
    linarith only [hh₀, hh₁]
  · have H : (∑ k ∈ range 256, ((pairI r k + pairI r (k + 1) : ℤ) : ℝ)) ≤
        10000 * 256 * (gridDenom : ℝ) := by
      exact_mod_cast checkedTotal r
    simp only [term, sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]
    rw [show (gridDenom : ℝ) = 16384000000000 by norm_num [gridDenom, scale]] at *
    simp only [Int.cast_add] at H
    dsimp [d]; norm_num; linarith only [H]

section

variable {f g : ℝ → ℝ} (h : ContinuousAdmissible f g)
include h

private noncomputable def cw (a x : ℝ) := Real.cos (a * x)

private noncomputable def sw (a x : ℝ) := Real.sin (a * x)

private theorem trigSums (a : ℝ) (ha : a ≠ 0) :
    (∫ x, f x * cw a x) + (∫ x, g x * cw a x) = 2 * Real.sin a / a ∧
    (∫ x, f x * sw a x) + (∫ x, g x * sw a x) = 0 := by
  constructor
  · rw [integral_weight_sum h (show Continuous (cw a) by unfold cw; fun_prop)]
    apply (eq_div_iff ha).2
    rw [mul_comm]
    unfold cw
    rw [intervalIntegral.mul_integral_comp_mul_left, integral_cos]
    simp [two_mul]
  · rw [integral_weight_sum h (show Continuous (sw a) by unfold sw; fun_prop)]
    apply (mul_right_inj' ha).mp
    unfold sw
    rw [intervalIntegral.mul_integral_comp_mul_left, integral_sin]
    simp

private theorem cosineMoment (a : ℝ) (ha : a ≠ 0) :
    (∫ x, continuousOverlap f g x * cw a x) ≤ (Real.sin a / a) ^ 2 := by
  have hc : Continuous (cw a) := by unfold cw; fun_prop
  have hs : Continuous (sw a) := by unfold sw; fun_prop
  obtain ⟨e₁, e₂⟩ := trigSums h a ha
  rw [(overlap_weight h hc).2]
  have he (p : ℝ × ℝ) : f p.1 * g p.2 * cw a (p.2 - p.1) =
      (f p.1 * cw a p.1) * (g p.2 * cw a p.2) + (f p.1 * sw a p.1) * (g p.2 * sw a p.2) := by
    simp only [cw, sw, mul_sub, Real.cos_sub]
    ring
  simp_rw [he]
  rw [integral_add ((integrable_f_mul h hc).mul_prod (integrable_g_mul h hc))
    ((integrable_f_mul h hs).mul_prod (integrable_g_mul h hs)),
    integral_prod_mul (fun x ↦ f x * cw a x) (fun x ↦ g x * cw a x),
    integral_prod_mul (fun x ↦ f x * sw a x) (fun x ↦ g x * sw a x)]
  rw [eq_neg_of_add_eq_zero_right e₂]
  rw [mul_div_assoc] at e₁
  have eq : (∫ x, g x * cw a x) = 2 * (Real.sin a / a) - (∫ x, f x * cw a x) := by
    linarith only [e₁]
  rw [eq]
  nlinarith only [sq_nonneg ((∫ x, f x * cw a x) - Real.sin a / a), sq_nonneg (∫ x, f x * sw a x)]

private theorem sineMoment : (∫ x, continuousOverlap f g x * sw π x) = 0 := by
  have hc : Continuous (cw π) := by unfold cw; fun_prop
  have hs : Continuous (sw π) := by unfold sw; fun_prop
  obtain ⟨e₁, e₂⟩ := trigSums h π Real.pi_ne_zero
  simp only [Real.sin_pi, mul_zero, zero_div] at e₁
  rw [(overlap_weight h hs).2]
  have he (p : ℝ × ℝ) : f p.1 * g p.2 * sw π (p.2 - p.1) =
      (f p.1 * cw π p.1) * (g p.2 * sw π p.2) - (f p.1 * sw π p.1) * (g p.2 * cw π p.2) := by
    simp only [cw, sw, mul_sub, Real.sin_sub]
    ring
  simp_rw [he]
  rw [integral_sub ((integrable_f_mul h hc).mul_prod (integrable_g_mul h hs))
    ((integrable_f_mul h hs).mul_prod (integrable_g_mul h hc)),
    integral_prod_mul (fun x ↦ f x * cw π x) (fun x ↦ g x * sw π x),
    integral_prod_mul (fun x ↦ f x * sw π x) (fun x ↦ g x * cw π x),
    eq_neg_of_add_eq_zero_right e₂, eq_neg_of_add_eq_zero_right e₁]
  ring

end

private noncomputable def L (f g v : ℝ → ℝ) := ∫ x, continuousOverlap f g x * v x

variable {f g : ℝ → ℝ} (h : ContinuousAdmissible f g)
include h

private lemma lAdd {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    L f g (fun x => u x + v x) = L f g u + L f g v := by
  simp only [L, mul_add, integral_add (overlap_weight h hu).1 (overlap_weight h hv).1]

private lemma lSub {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    L f g (fun x => u x - v x) = L f g u - L f g v := by
  simp only [L, mul_sub, integral_sub (overlap_weight h hu).1 (overlap_weight h hv).1]

omit h in
private lemma lScale (v : ℝ → ℝ) (c : ℝ) : L f g (fun x => c * v x) = c * L f g v := by
  simp only [L, mul_left_comm (continuousOverlap f g _), integral_const_mul]

private lemma lConst (c : ℝ) : L f g (fun _ => c) = c := by
  simp [L, integral_mul_const, integral_overlap h]

private lemma lSum {ι : Type*} (s : Finset ι) (v : ι → ℝ → ℝ) (hv : ∀ i, Continuous (v i)) :
    L f g (fun x => ∑ i ∈ s, v i x) = ∑ i ∈ s, L f g (v i) := by
  simp only [L, mul_sum, integral_finsetSum _ (fun i _ => (overlap_weight h (hv i)).1)]

private noncomputable def meanDiff (f g : ℝ → ℝ) := (∫ x, g x * x) - ∫ x, f x * x

private lemma firstMoment : L f g (fun x => x) = meanDiff f g := by
  rw [L, (overlap_weight h continuous_id').2]
  have he (p : ℝ × ℝ) :
      f p.1 * g p.2 * (p.2 - p.1) = f p.1 * (g p.2 * p.2) - (f p.1 * p.1) * g p.2 := by
    ring
  simp_rw [he]
  rw [integral_sub (h.integrable_f.mul_prod (integrable_g_mul h continuous_id'))
    ((integrable_f_mul h continuous_id').mul_prod h.integrable_g),
    integral_prod_mul f (fun y => g y * y), integral_prod_mul (fun x => f x * x) g, h.integral_f,
      integral_g h]
  simp [meanDiff]

private lemma secondMoment : L f g (fun x => x ^ 2) = 2 / 3 + (meanDiff f g) ^ 2 / 2 := by
  simpa [L, meanDiff] using overlap_quadratic h 0

private lemma meanBound : |meanDiff f g| ≤ 2 := by
  have H (x : ℝ) : |continuousOverlap f g x * x| ≤ continuousOverlap f g x * 2 := by
    by_cases hx : x ∈ continuousTranslationInterval
    · rw [abs_mul, abs_of_nonneg (continuousOverlap_nonneg h x)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hx) (continuousOverlap_nonneg h x)
    · simp [overlap_zero h _ hx]
  have h₁ := integral_mono ((overlap_weight h continuous_id').1.abs)
    ((integrable_overlap h).mul_const 2) H
  rw [integral_mul_const, integral_overlap h, one_mul] at h₁
  rw [← firstMoment h, L]
  have ht := norm_integral_le_integral_norm (μ := volume)
    (f := fun x => continuousOverlap f g x * x)
  simp only [Real.norm_eq_abs] at ht
  exact ht.trans h₁

private noncomputable def signedW (r : Fin 3) (e x : ℝ) := evenPart r x + e * oddPart r x

-- Complete each Fourier square before taking a nonnegative combination of the bounds.
private lemma rowMoment (r : Fin 3) (e : ℝ) :
    (constCoeff r : ℝ) + linearCoeff r * (e * meanDiff f g) + quadCoeff r * (2 / 3 +
      (meanDiff f g) ^ 2 / 2) -
      ∑ j : Fin 6, (cosCoeff r j : ℝ) * (sincLimitNum j / (10000 : ℝ)) ^ 2 ≤
        L f g (signedW r e) := by
  have hcs (j : Fin 6) :
      L f g (fun x => Real.cos (frequency j.castSucc * x)) ≤
        (sincLimitNum j / (10000 : ℝ)) ^ 2 := by
    have hw : 0 < frequency j.castSucc := by
      fin_cases j <;> norm_num [frequency, frequencyNum, Fin.castSucc]
    apply (cosineMoment h _ hw.ne').trans
    rw [← sq_abs (Real.sin _ / _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (sincBounds j) 2
  have hS := sum_le_sum (s := univ) fun (j : Fin 6) _ => mul_le_mul_of_nonneg_left (hcs j)
    (show 0 ≤ (cosCoeff r j : ℝ) by exact_mod_cast nonnegB r j)
  unfold signedW evenPart oddPart
  simp (disch := fun_prop) only [lAdd h, lScale, lSub h, lConst h, lSum h, secondMoment h]
  have hx : L f g (HMul.hMul (linearCoeff r : ℝ)) = (linearCoeff r : ℝ) * meanDiff f g :=
    (lScale (f := f) (g := g) (fun x => x) (linearCoeff r : ℝ)).trans (congrArg _ (firstMoment h))
  have hs : L f g (fun x => Real.sin (Real.pi * x)) = 0 := sineMoment h
  rw [hs, hx]; linarith only [hS]

omit h in
private lemma chooseRow {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 2) : ∃ r : Fin 3,
    3797 ≤ (constCoeff r : ℝ) + linearCoeff r * m + quadCoeff r * (2 / 3 + m ^ 2 / 2) - ∑ j : Fin 6,
      (cosCoeff r j : ℝ) * (sincLimitNum j / (10000 : ℝ)) ^ 2 := by
  by_cases h₁ : m ≤ 1 / 20
  · refine ⟨0, ?_⟩
    norm_num [constCoeff, linearCoeff, quadCoeff, cosCoeff, sincLimitNum, Fin.sum_univ_succ]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr h₁)]
  by_cases h₂ : m ≤ 1 / 5
  · refine ⟨1, ?_⟩
    norm_num [constCoeff, linearCoeff, quadCoeff, cosCoeff, sincLimitNum, Fin.sum_univ_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h₁)) (sub_nonneg.mpr h₂)]
  · refine ⟨2, ?_⟩
    norm_num [constCoeff, linearCoeff, quadCoeff, cosCoeff, sincLimitNum, Fin.sum_univ_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h₂)) (sub_nonneg.mpr hm')]

private lemma scoreUpper {v : ℝ → ℝ} (hv : Continuous v) : L f g v ≤ continuousPairScore f g *
    (∫ x in (-2 : ℝ)..2, max 0 (v x)) := by
  let q := continuousPairScore f g
  unfold L
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := continuousTranslationInterval)
    (fun x hx => by simp [overlap_zero h x hx])]
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  apply setIntegral_mono_on (overlap_weight h hv).1.integrableOn
    (show Continuous (fun x => continuousPairScore f g * max 0 (v x)) by fun_prop).integrableOn_Icc
      measurableSet_Icc
  intro x hx
  change continuousOverlap f g x * v x ≤ q * max 0 (v x)
  calc _ ≤ continuousOverlap f g x * max 0 (v x) :=
          mul_le_mul_of_nonneg_left (le_max_right ..) (continuousOverlap_nonneg h x)
       _ ≤ _ := mul_le_mul_of_nonneg_right (le_csSup h.overlapValues_bddAbove ⟨x, hx,
         rfl⟩) (le_max_left ..)

private lemma whitePair : (379005 : ℝ) / 1000000 ≤ continuousPairScore f g := by
  let m := meanDiff f g
  obtain ⟨r, hr⟩ := chooseRow (abs_nonneg m) (meanBound h)
  let e : ℝ := if 0 ≤ m then 1 else -1
  have hm : e * m = |m| := by
    dsimp [e]; split_ifs with hh
    · simp [abs_of_nonneg hh]
    · simp [abs_of_neg (lt_of_not_ge hh)]
  have hl := rowMoment h r e
  change _ + _ * (e * m) + _ * (2 / 3 + m ^ 2 / 2) - _ ≤ _ at hl
  rw [hm, ← sq_abs m] at hl
  have he : e = 1 ∨ e = -1 := by dsimp [e]; split <;> simp
  have hc : Continuous (signedW r e) := by unfold signedW evenPart oddPart; fun_prop
  have hv : (∫ x in (-2 : ℝ)..2, max 0 (signedW r e x)) ≤ 10016 := by
    rcases he with h₁ | h₁
    · simpa [signedW, weight, h₁] using areaUpper r
    · have H (x : ℝ) : signedW r e x = weight r (-x) := by simp [signedW, weight, h₁, evenNeg,
      oddNeg]
      simp_rw [H]
      have hh := intervalIntegral.integral_comp_neg (a := (-2 : ℝ)) (b := 2) (fun x => max 0
        (weight r x))
      simpa using hh.trans_le (by simpa using areaUpper r)
  have hub := (scoreUpper h hc).trans
    (mul_le_mul_of_nonneg_left hv (continuousPairScore_mem_unit h).1)
  linarith only [hr.trans (hl.trans hub)]

end White

/-- **White's lower bound for the minimum-overlap constant.** The continuous Erdős minimum-overlap
constant $C_{1b}$ satisfies $0.379005 \le C_{1b}$.

Source: White 2022 and Optimization Problems 1b. -/
public theorem lowerBound_W2022_holds : lowerBound_W2022 := by
  apply continuousMinimumOverlapConstant_isGreatest.2
  intro f g h
  exact White.whitePair h

end MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted
