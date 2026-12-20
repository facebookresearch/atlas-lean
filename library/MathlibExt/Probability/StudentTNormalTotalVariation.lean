/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.Distributions.StudentT
import MathlibExt.Analysis.SpecialFunctions.Gamma.LogConvexShift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# A sharp upper bound on the Student to normal total variation distance

Source: AimPL: Stein's method and applications in high-dimensional statistics, Section 1, Problem
1.25, https://aimpl.org/steinhd/1/. UnsolvedMath record UM-20002583 (`AIM-PROBABILITY-0025`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The proof compares the density ratio to a cubic Taylor lower bound up to its crossing.
Integrating the resulting Gaussian polynomial gives the sharp leading constant.
-/

@[expose] public section

namespace MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open scoped ENNReal

/-- The density of Student's `t` distribution with `r > 0` degrees of freedom,
`Γ((r + 1)/2) / (√(r π) Γ(r/2)) · (1 + x²/r)^{-(r+1)/2}`. -/
noncomputable def studentTDensity (r x : ℝ) : ℝ :=
  Real.Gamma ((r + 1) / 2) / (Real.sqrt (r * Real.pi) * Real.Gamma (r / 2)) *
    (1 + x ^ 2 / r) ^ (-(r + 1) / 2)

/-- `(1/2) ∫ |studentTDensity r - φ|` with `φ = ProbabilityTheory.gaussianPDFReal 0 1`, for every
real `r`. For `r > 0` it is the total variation distance `d_TV(t_r, Z) = (1/2) ∫ |f_r - φ|` between
Student's `t_r` and the standard normal law `Z ∼ N(0, 1)`; for `r ≤ 0`, `studentTDensity r` is `0`
(`√(r π) = 0`), so the value is `1/2` and is not a distance between those laws. -/
noncomputable def tvStudentNormal (r : ℝ) : ℝ :=
  (1 / 2) * ∫ x, |studentTDensity r x - ProbabilityTheory.gaussianPDFReal 0 1 x|

/-- Pinelis's sharp constant for the total variation distance,
`κ = (1/2) √((7 + 5√2)/(π e^{1+√2})) = 0.3164…` (twice the constant `C` of his Theorem 1.2,
which bounds `d_Ko = (1/2) d_TV`). -/
noncomputable def pinelisConstant : ℝ :=
  Real.sqrt ((7 + 5 * Real.sqrt 2) / (Real.pi * Real.exp (1 + Real.sqrt 2))) / 2

/-- AimPL Problem 1.25 (a), with the sharp constant: `d_TV(t_r, Z) < κ / r` for every real
`r ≥ 4`. -/
def tvStudentNormalUpperBound : Prop :=
  ∀ r : ℝ, 4 ≤ r → tvStudentNormal r < pinelisConstant / r


private noncomputable def ratioSq (r : ℝ) : ℝ :=
  (Gamma ((r + 1) / 2) / Gamma (r / 2)) ^ 2 / (r / 2)

private lemma ratioSq_pos {r : ℝ} (hr : 0 < r) : 0 < ratioSq r := by
  have := Gamma_pos_of_pos (show 0 < (r + 1) / 2 by positivity)
  have := Gamma_pos_of_pos (show 0 < r / 2 by positivity)
  unfold ratioSq
  positivity

private lemma ratioSq_le_one {r : ℝ} (hr : 0 < r) : ratioSq r ≤ 1 := by
  have h := Gamma_mul_Gamma_le_Gamma_mul_Gamma_of_nonneg (1/2) (1/2) (r/2)
    (by norm_num) (by norm_num) (by linarith)
  rw [show r/2 - 1/2 + 1 = (r+1)/2 by ring,
    show r/2 - 1/2 - 1/2 + 1 = r/2 by ring, Gamma_add_one (by positivity : r / 2 ≠ 0)] at h
  have hg := Gamma_pos_of_pos (show 0 < r / 2 by positivity)
  rw [ratioSq, div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)]
  nlinarith only [h]

private lemma ratioSq_prod {r : ℝ} (hr : 0 < r) :
    ratioSq r * ratioSq (r+1) = r/(r+1) := by
  have h := Gamma_pos_of_pos (show 0 < r/2 by positivity)
  have h' := Gamma_pos_of_pos (show 0 < (r+1)/2 by positivity)
  rw [ratioSq, ratioSq, show (r+1+1)/2 = r/2 + 1 by ring, Gamma_add_one (by positivity)]
  field_simp

private noncomputable def rat (r : ℝ) : ℝ := (4*r-1)/(4*r+1)

-- Along each progression of step two the ratio to the rational comparison decreases to one.
private lemma ratio_lower {r : ℝ} (hr : 4 ≤ r) : rat r ≤ ratioSq r := by
  have step (t : ℝ) (ht : 4 ≤ t) : ratioSq (t+2) / rat (t+2) ≤ ratioSq t / rat t := by
    have h₁ := ratioSq_prod (show 0 < t by linarith)
    have h₂ := ratioSq_prod (show 0 < t+1 by linarith)
    rw [show t+1+1 = t+2 by ring] at h₂
    have h₃ := ratioSq_pos (show 0 < t+1 by linarith)
    have hb : 0 < rat t := div_pos (by linarith) (by linarith)
    have hb' : 0 < rat (t+2) := div_pos (by linarith) (by linarith)
    apply (div_le_div_iff₀ hb' hb).2
    apply (mul_le_mul_iff_left₀ h₃).mp
    calc
      _ = (t+1)/(t+2) * rat t := by rw [← h₂]; ring
      _ ≤ t/(t+1) * rat (t+2) := by
        unfold rat
        field_simp [show 0 < t+1 by linarith, show 0 < t+2 by linarith,
          show 0 < 4*t+1 by linarith, show 0 < 4*(t+2)+1 by linarith]; nlinarith
      _ = _ := by rw [← h₁]; ring
  have chain (n : ℕ) : ratioSq (r+2*n) / rat (r+2*n) ≤ ratioSq r / rat r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, show r+2*((n:ℝ)+1) = (r+2*n)+2 by ring]
      exact (step _ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans ih
  have crude (t : ℝ) (ht : 4 ≤ t) : t/(t+1) ≤ ratioSq t / rat t := by
    have ht' : 0 < t := by linarith
    have ha := ratioSq_pos ht'
    have hb : 0 < rat t := div_pos (by linarith) (by linarith)
    have hb₁ : rat t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    calc
      t/(t+1) = ratioSq t * ratioSq (t+1) := (ratioSq_prod ht').symm
      _ ≤ ratioSq t := mul_le_of_le_one_right ha.le (ratioSq_le_one (by linarith))
      _ ≤ _ := (le_div_iff₀ hb).2 (mul_le_of_le_one_right ha.le hb₁)
  have hb : 0 < rat r := div_pos (by linarith) (by linarith)
  apply (one_le_div hb).1
  by_contra! h
  let q := ratioSq r / rat r
  have hq : 0 < 1-q := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt (1/(1-q))
  have hn' : 1 < (n:ℝ)*(1-q) := (div_lt_iff₀ hq).1 hn
  have ht : 4 ≤ r + 2*(n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbad := (crude _ ht).trans (chain n)
  change (r+2*n)/(r+2*n+1) ≤ q at hbad
  have := (div_le_iff₀ (show 0 < r+2*(n:ℝ)+1 by linarith)).1 hbad
  nlinarith [mul_nonneg (show 0 ≤ r+(n:ℝ)+1 by positivity) hq.le]

private noncomputable def amp (r : ℝ) : ℝ := sqrt (ratioSq r)
private noncomputable def lower (r : ℝ) : ℝ := 1 - 1/(4*r) + 1/(32*r^2) - 5/(512*r^3)

private lemma lower_pos {r : ℝ} (hr : 4 ≤ r) : 0 < lower r := by
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hr
  unfold lower
  field_simp
  ring_nf
  positivity

private lemma lower_le_amp {r : ℝ} (hr : 4 ≤ r) : lower r ≤ amp r := by
  have hpol : (lower r)^2 ≤ rat r := by
    obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hr
    unfold lower rat
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hs := sq_sqrt (ratioSq_pos (show 0 < r by linarith)).le
  unfold amp
  nlinarith [hpol.trans (ratio_lower hr), sqrt_nonneg (ratioSq r)]

private noncomputable def a₁ (w : ℝ) := (1+2*w-w^2)/4
private noncomputable def a₂ (w : ℝ) := (-3-12*w-30*w^2+28*w^3-3*w^4)/96
private noncomputable def weight (r w : ℝ) := (1/r+1/(4*r^3))*a₁ w + a₂ w/r^2
private noncomputable def cubic (y : ℝ) := 1+y+y^2/2+y^3/6
private noncomputable def logUpper (u : ℝ) := u-u^2/2+u^3/3-u^4/(4*(1+u))
private noncomputable def exponentLower (r w : ℝ) := w/2-(r+1)/2*logUpper (w/r)

-- Homogenize w as X/V. D and N have equal degree in (X,V), and N/D is the exponent bound.
private noncomputable def den (r X V : ℝ) := 24*r^3*(r*V+X)*V^3
private noncomputable def num (r X V : ℝ) := 12*X*r^3*(r*V+X)*V^2 - (r+1)*
  (12*X*r^3*V^3+6*X^2*r^2*V^2-2*X^3*r*V+X^4)
private noncomputable def ampNum (r : ℝ) := 512*r^3-128*r^2+16*r-5
private noncomputable def weightNum (r X V : ℝ) := (24*r^2+6)*(V^2+2*X*V-X^2)*V^2 +
  r*(-3*V^4-12*X*V^3-30*X^2*V^2+28*X^3*V-3*X^4)
private noncomputable def taylorNum (d n : ℝ) := 6*d^3+6*n*d^2+3*n^2*d+n^3
private noncomputable def certificate (r X V : ℝ) :=
  V^4*ampNum r*taylorNum (den r X V) (num r X V) -
    32*(den r X V)^3*(96*r^3*V^4-weightNum r X V)

-- On each of the three unit intervals, use the distances to its endpoints as variables.
-- The resulting homogeneous polynomial has only nonnegative coefficients in h, k and r-4.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Normalize the three bivariate polynomial certificates before checking their coefficients.
private lemma certificate_nonneg {r w : ℝ} (hr : 4 ≤ r) (hw : 0 ≤ w) (hw' : w ≤ 3) :
    0 ≤ certificate r w 1 := by
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hr
  have box (i : ℕ) (hi : i ≤ 2) (h k : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k) :
      0 ≤ certificate (4+t) ((i:ℝ)*h+(i+1:ℝ)*k) (h+k) := by
    interval_cases i <;> norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
      unfold certificate ampNum taylorNum den num weightNum <;> ring_nf <;> positivity
  obtain h | h := le_or_gt w 1
  · simpa only [Nat.cast_zero, zero_mul, zero_add, one_mul, sub_add_cancel] using
      box 0 (by decide) (1-w) w (by linarith) hw
  obtain h' | h' := le_or_gt w 2
  · convert box 1 (by decide) (2-w) (w-1) (by linarith) (by linarith) using 2 <;> push_cast <;> ring
  · convert box 2 (by decide) (3-w) (w-2) (by linarith) (by linarith) using 2 <;> push_cast <;> ring

private lemma exponent_eq {r w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) :
    exponentLower r w = num r w 1 / den r w 1 := by
  have : 0 < 1+w/r := by positivity
  unfold exponentLower logUpper num den
  field_simp; ring

private lemma lower_eq {r : ℝ} (hr : 0 < r) : lower r = ampNum r / (512*r^3) := by
  unfold lower ampNum
  field_simp; ring

private lemma cubic_eq {d : ℝ} (hd : 0 < d) (n : ℝ) :
    cubic (n/d) = taylorNum d n / (6*d^3) := by
  unfold cubic taylorNum
  field_simp; ring

private lemma polynomial_bound {r w : ℝ} (hr : 4 ≤ r) (hw : 0 ≤ w) (hw' : w ≤ 3) :
    1-lower r*cubic (exponentLower r w) ≤ weight r w := by
  have hr₀ : 0 < r := by linarith
  have hd : 0 < den r w 1 := by unfold den; positivity
  have hb : weight r w = weightNum r w 1/(96*r^3) := by
    unfold weight weightNum a₁ a₂
    field_simp; ring
  rw [exponent_eq hr₀ hw, lower_eq hr₀, cubic_eq hd, hb]
  have hp := certificate_nonneg hr hw hw'
  unfold certificate at hp
  simp only [one_pow, one_mul, mul_one] at hp
  field_simp; nlinarith only [hp]

private noncomputable def edge : ℝ := 167/100

set_option maxHeartbeats 1000000 in
-- The endpoint uses degree-twelve polynomials with large rational coefficients.
private lemma endpoint_bound {r : ℝ} (hr : 4 ≤ r) :
    1 ≤ lower r * cubic (exponentLower r (edge^2)) := by
  have hr₀ : 0 < r := by linarith
  have hd : 0 < den r (edge^2) 1 := by unfold den; positivity
  rw [lower_eq hr₀, exponent_eq hr₀ (sq_nonneg _), cubic_eq hd]
  rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
  apply sub_nonneg.mp
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hr
  unfold ampNum taylorNum den num edge
  ring_nf
  positivity

private lemma increasing {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (df : ∀ x ∈ D, HasDerivAt f (f' x) x) (hp : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD (fun x hx => (df x hx).continuousAt.continuousWithinAt)
    (fun x hx => (df x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hp x (interior_subset hx))

private lemma decreasing {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (df : ∀ x ∈ D, HasDerivAt f (f' x) x) (hp : ∀ x ∈ D, f' x ≤ 0) : AntitoneOn f D := by
  intro x hx y hy hxy
  exact neg_le_neg_iff.mp (increasing hD (fun u hu => (df u hu).neg)
    (fun u hu => neg_nonneg.mpr (hp u hu)) hx hy hxy)

private lemma logUpper_ge {u : ℝ} (hu : 0 ≤ u) : log (1+u) ≤ logUpper u := by
  let f (x : ℝ) := logUpper x - log (1+x)
  have df (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : HasDerivAt f (x^4/(4*(1+x)^2)) x := by
    have hx' : 0 < 1+x := by linarith [show 0 ≤ x from hx]
    have d := (hasDerivAt_id x).const_add 1
    have hd := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub
      ((hasDerivAt_pow 4 x).div (d.const_mul 4) (by dsimp; positivity))).sub (d.log hx'.ne')
    convert hd using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp
      ring
  have h := increasing (convex_Ici 0) df (fun x _ => by positivity)
    (show (0:ℝ) ∈ Ici 0 from le_rfl) hu hu
  dsimp [f] at h
  norm_num [logUpper] at h ⊢
  linarith

private lemma cubic_le_exp (y : ℝ) : cubic y ≤ exp y := by
  let g (x : ℝ) := exp x - (1+x+x^2/2)
  let f (x : ℝ) := exp x - cubic x
  have dg (x : ℝ) : HasDerivAt g (exp x-(1+x)) x := by
    convert (hasDerivAt_exp x).sub (((hasDerivAt_id x).const_add 1).add
      ((hasDerivAt_pow 2 x).div_const 2)) using 1
    · rfl
    · simp
  have df (x : ℝ) : HasDerivAt f (g x) x := by
    convert (hasDerivAt_exp x).sub ((((hasDerivAt_id x).const_add 1).add
      ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 6)) using 1
    · rfl
    · simp [g]; ring
  have gm : Monotone g := fun _ _ h => increasing convex_univ (fun x _ => dg x)
    (fun x _ => by linarith [add_one_le_exp x]) trivial trivial h
  have g₀ : g 0 = 0 := by norm_num [g]
  have f₀ : f 0 = 0 := by norm_num [f, cubic]
  suffices 0 ≤ f y by simpa [f] using this
  rw [← f₀]
  rcases le_total 0 y with h | h
  · exact increasing (convex_Ici 0) (fun x _ => df x)
      (fun x hx => g₀ ▸ gm (show 0 ≤ x from hx)) (le_rfl : (0:ℝ) ≤ 0) h h
  · exact decreasing (convex_Iic 0) (fun x _ => df x)
      (fun x hx => g₀ ▸ gm (show x ≤ 0 from hx)) h (le_rfl : (0:ℝ) ≤ 0) h

private noncomputable def phi (x : ℝ) := gaussianPDFReal 0 1 x
private lemma phi_eq (x : ℝ) : phi x = (sqrt (2*Real.pi))⁻¹ * exp (-(x^2)/2) := by
  simp [phi, gaussianPDFReal]
private lemma phi_pos (x : ℝ) : 0 < phi x := by rw [phi_eq]; positivity
private lemma dphi (x : ℝ) : HasDerivAt phi (-x*phi x) x := by
  rw [funext phi_eq]
  convert (((hasDerivAt_pow 2 x).neg.div_const 2).exp.const_mul (sqrt (2*Real.pi))⁻¹) using 1
  simp
  ring

private noncomputable def curve (r x : ℝ) :=
  x^2/2 - (r+1)/2 * log (1+x^2/r)
private lemma student_eq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    studentTDensity r x = phi x * (amp r * exp (curve r x)) := by
  have hp : 0 < 1+x^2/r := by positivity
  have h₁ := Gamma_pos_of_pos (show 0 < (r+1)/2 by positivity)
  have h₂ := Gamma_pos_of_pos (show 0 < r/2 by positivity)
  have hAmp : amp r = Gamma ((r+1)/2) / Gamma (r/2) / sqrt (r/2) := by
    rw [amp, ratioSq, sqrt_div (sq_nonneg _), sqrt_sq (by positivity)]
  rw [studentTDensity, phi_eq, hAmp, rpow_def_of_pos hp, curve]
  calc
    _ = (Gamma ((r+1)/2) / Gamma (r/2) / sqrt (r/2)) * (sqrt (2*Real.pi))⁻¹ *
        exp (-(x^2)/2 + (x^2/2-(r+1)/2*log (1+x^2/r))) := by
      rw [sqrt_mul hr.le, sqrt_div hr.le, sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      · field_simp
      · congr 1; ring
    _ = _ := by rw [exp_add]; ring

private lemma student_taylor {r : ℝ} (hr : 4 ≤ r) (x : ℝ) :
    lower r * cubic (exponentLower r (x^2)) ≤ amp r * exp (curve r x) := by
  have he : exponentLower r (x^2) ≤ curve r x := by
    unfold exponentLower curve
    have h := logUpper_ge (show 0 ≤ x^2/r by positivity)
    gcongr
  calc
    _ ≤ lower r * exp (exponentLower r (x^2)) := by
      exact mul_le_mul_of_nonneg_left (cubic_le_exp _) (lower_pos hr).le
    _ ≤ _ := mul_le_mul (lower_le_amp hr) (exp_le_exp.mpr he) (exp_pos _).le (sqrt_nonneg _)

private lemma dcurve {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (curve r) (x*(x^2-1)/(r+x^2)) x := by
  have hp : 0 < 1+x^2/r := by positivity
  have hlog := (((hasDerivAt_pow 2 x).div_const r).const_add 1).log hp.ne'
  convert ((hasDerivAt_pow 2 x).div_const 2).sub (hlog.const_mul ((r+1)/2)) using 1
  · rfl
  · simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp [show 0 < r+x^2 by positivity]
    ring

private lemma crossing {r : ℝ} (hr : 4 ≤ r) : ∃ z ∈ Icc 1 edge,
    (∀ x, 0 ≤ x → x ≤ z → studentTDensity r x ≤ phi x) ∧
    (∀ x, z ≤ x → phi x ≤ studentTDensity r x) := by
  have hr' : 0 < r := by linarith
  let F (x : ℝ) := amp r * exp (curve r x)
  have dF (x : ℝ) : HasDerivAt F (amp r * (exp (curve r x) * (x*(x^2-1)/(r+x^2)))) x :=
    (dcurve hr' x).exp.const_mul _
  have down : AntitoneOn F (Icc 0 1) := decreasing (convex_Icc 0 1) (fun x _ => dF x)
    (fun x hx => by
      have hsq : x^2 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
      exact mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (mul_nonpos_of_nonneg_of_nonpos
        (exp_pos _).le (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx.1
          (sub_nonpos.mpr hsq)) (by positivity))))
  have up : MonotoneOn F (Ici 1) := increasing (convex_Ici 1) (fun x _ => dF x)
    (fun x hx => by
      have h : 1 ≤ x := hx
      have : 0 ≤ x^2-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+1 by linarith)]
      have : 0 ≤ amp r := sqrt_nonneg _
      positivity)
  have h₀ : F 0 ≤ 1 := by
    have h := ratioSq_le_one hr'
    simpa [F, curve, amp] using (show sqrt (ratioSq r) ≤ 1 by
      nlinarith [sq_sqrt (ratioSq_pos hr').le, sqrt_nonneg (ratioSq r)])
  have hlo : F 1 ≤ 1 := (down (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by norm_num : (0:ℝ) ≤ 1)).trans h₀
  have hhi : 1 ≤ F edge := (endpoint_bound hr).trans (student_taylor hr edge)
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x => (dF x).continuousAt
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc (by norm_num [edge] : (1:ℝ) ≤ edge)
    hcont.continuousOn ⟨hlo,hhi⟩
  refine ⟨z,hz,?_,?_⟩
  · intro x hx hxz
    rw [student_eq hr']
    apply mul_le_of_le_one_right (phi_pos x).le
    change F x ≤ 1
    rcases le_total x 1 with h | h
    · exact (down ⟨le_rfl,zero_le_one⟩ ⟨hx,h⟩ hx).trans h₀
    · exact heq ▸ up h hz.1 hxz
  · intro x hx
    rw [student_eq hr']
    apply le_mul_of_one_le_right (phi_pos x).le
    change 1 ≤ F x
    exact heq ▸ up hz.1 (hz.1.trans hx) hx

private lemma student_mass {r : ℝ} (hr : 0 < r) : ∫ x, studentTDensity r x = 1 := by
  have hg := Gamma_pos_of_pos (show 0 < r/2 by positivity)
  have hk := Gamma_pos_of_pos (show 0 < (r+1)/2 by positivity)
  have hs : 0 < sqrt (r*Real.pi) := sqrt_pos.mpr (by positivity)
  have hc : 0 ≤ Gamma ((r+1)/2) / (sqrt (r*Real.pi) * Gamma (r/2)) := by positivity
  have hp (x : ℝ) : 0 < 1+x^2/r := by positivity
  have hpos (x : ℝ) : 0 ≤ studentTDensity r x := mul_nonneg hc (rpow_nonneg (hp x).le _)
  have hm : Measurable (studentTDensity r) := by unfold studentTDensity; fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpos) hm.aestronglyMeasurable]
  simp only [studentTDensity, ENNReal.ofReal_mul hc, neg_div]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_one_add_sq_div_rpow_neg hr (by linarith),
    ← ENNReal.ofReal_mul hc, show (r+1)/2-1/2 = r/2 by ring]
  have he : Gamma ((r+1)/2)/(sqrt (r*Real.pi)*Gamma (r/2)) *
      (sqrt (r*Real.pi)*Gamma (r/2)/Gamma ((r+1)/2)) = 1 := by field_simp
  rw [he]; simp

private lemma tv_interval {r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z)
    (inside : ∀ x, 0 ≤ x → x ≤ z → studentTDensity r x ≤ phi x)
    (outside : ∀ x, z ≤ x → phi x ≤ studentTDensity r x) :
    tvStudentNormal r = ∫ x in (-z)..z, phi x - studentTDensity r x := by
  let g (x : ℝ) := phi x - studentTDensity r x
  have hs := student_mass hr
  have hi : Integrable (studentTDensity r) := by
    by_contra hn
    rw [integral_undef hn] at hs
    norm_num at hs
  have hg : Integrable g := (integrable_gaussianPDFReal 0 1).sub hi
  have hg₀ : ∫ x, g x = 0 := by
    dsimp [g, phi]
    rw [integral_sub (integrable_gaussianPDFReal 0 1) hi, hs]
    have hφ : ∫ x : ℝ, gaussianPDFReal 0 1 x = 1 := by
      exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
    rw [hφ, sub_self]
  have rev (x : ℝ) : g |x| = g x := by simp [g, phi_eq, studentTDensity, sq_abs]
  have eq (x : ℝ) : |studentTDensity r x - phi x| = 2*(Icc (-z) z).indicator g x - g x := by
    rw [abs_sub_comm]
    change |g x| = _
    by_cases h : x ∈ Icc (-z) z
    · have ha := inside |x| (abs_nonneg x) (abs_le.mpr ⟨h.1,h.2⟩)
      have hp : 0 ≤ g |x| := sub_nonneg.mpr ha
      rw [rev] at hp
      rw [indicator_of_mem h, abs_of_nonneg hp]; ring
    · have ha : z ≤ |x| := le_of_lt (lt_of_not_ge (fun hx => h (abs_le.mp hx)))
      have hp : g |x| ≤ 0 := sub_nonpos.mpr (outside _ ha)
      rw [rev] at hp
      rw [indicator_of_notMem h, abs_of_nonpos hp]; ring
  change (1/2:ℝ) * (∫ x, |studentTDensity r x - phi x|) = _
  simp_rw [eq]
  rw [integral_sub ((hg.indicator measurableSet_Icc).const_mul 2) hg, integral_const_mul,
    integral_indicator measurableSet_Icc, hg₀, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]
  ring

private noncomputable def p₁ (x : ℝ) := (x^3+x)/4
private noncomputable def p₂ (x : ℝ) := (3*x^7-7*x^5-5*x^3-3*x)/96
private noncomputable def primitive (r x : ℝ) :=
  (1/r+1/(4*r^3))*(p₁ x*phi x)+(p₂ x*phi x)/r^2

private lemma dlead (x : ℝ) : HasDerivAt (fun u => p₁ u * phi u) (a₁ (x^2)*phi x) x := by
  convert (((hasDerivAt_pow 3 x).add (hasDerivAt_id x)).div_const 4).mul (dphi x) using 1
  · rfl
  · simp [a₁]; ring

private lemma dprimitive (r x : ℝ) : HasDerivAt (primitive r) (weight r (x^2)*phi x) x := by
  have d₂ := (((((hasDerivAt_pow 7 x).const_mul 3).sub ((hasDerivAt_pow 5 x).const_mul 7)).sub
    ((hasDerivAt_pow 3 x).const_mul 5)).sub ((hasDerivAt_id x).const_mul 3)).div_const 96
  convert ((dlead x).const_mul (1/r+1/(4*r^3))).add ((d₂.mul (dphi x)).div_const (r^2)) using 1
  · rfl
  · simp [weight, a₂]; ring

private lemma tv_le_primitive {r : ℝ} (hr : 4 ≤ r) :
    ∃ z ∈ Icc 1 edge, tvStudentNormal r ≤ 2 * primitive r z := by
  obtain ⟨z,hz,hin,hout⟩ := crossing hr
  have hr' : 0 < r := by linarith
  have hz' : -z ≤ z := by linarith [hz.1]
  have hc : Continuous phi := continuous_iff_continuousAt.mpr fun x => (dphi x).continuousAt
  have hf : Continuous (studentTDensity r) := by
    simp_rw [funext (student_eq hr')]
    exact hc.mul (continuous_const.mul (continuous_iff_continuousAt.mpr
      fun x => ((dcurve hr' x).exp).continuousAt))
  have hw : Continuous (fun x => weight r (x^2)*phi x) := by unfold weight a₁ a₂; fun_prop
  refine ⟨z,hz,?_⟩
  rw [tv_interval hr' (by linarith [hz.1]) hin hout]
  calc
    _ ≤ ∫ x in (-z)..z, weight r (x^2)*phi x := by
      apply intervalIntegral.integral_mono_on hz' ((hc.sub hf).intervalIntegrable ..)
        (hw.intervalIntegrable ..)
      intro x hx
      have hx' : x^2 ≤ 3 := by
        have := mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ z+x by linarith [hx.1])
        have h := sq_le_sq' (show -edge ≤ z by norm_num [edge] at *; linarith [hz.1]) hz.2
        norm_num [edge] at h
        nlinarith
      change phi x - studentTDensity r x ≤ _
      rw [student_eq hr']
      have h := polynomial_bound hr (sq_nonneg x) hx'
      have h' := student_taylor hr x
      nlinarith only [mul_le_mul_of_nonneg_left h (phi_pos x).le,
        mul_le_mul_of_nonneg_left h' (phi_pos x).le]
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dprimitive r x)
        (hw.intervalIntegrable ..)]
      simp [primitive, p₁, p₂, phi_eq]
      ring

private lemma correction_neg {r z : ℝ} (hr : 4 ≤ r) (hz : z ∈ Icc 1 edge) :
    p₂ z + p₁ z/(4*r) < 0 := by
  have hr' : 0 < r := by linarith
  have hz' : 0 < z := by linarith [hz.1]
  have hp : 0 ≤ p₁ z := by unfold p₁; positivity
  have h₁ : p₁ z/(4*r) ≤ p₁ z/16 := div_le_div_of_nonneg_left hp (by norm_num) (by linarith)
  let w := z^2
  have hw : 0 ≤ w := sq_nonneg _
  have hwe : w ≤ 14/5 := by
    have h := mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ edge+z by unfold edge; positivity)
    dsimp [w,edge] at *; nlinarith
  have hn : 6*w^3-14*w^2-7*w-3 < 0 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hwe) (sq_nonneg w),
      mul_nonneg (sub_nonneg.mpr hwe) hw, hwe]
  have h₂ : p₂ z + p₁ z/16 = z*(6*w^3-14*w^2-7*w-3)/192 := by unfold p₂ p₁; dsimp [w]; ring
  linarith [h₂, div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz' hn) (show (0:ℝ) < 192 by norm_num)]

private lemma peak (z : ℝ) (hz : 0 ≤ z) : 2*(p₁ z*phi z) ≤ pinelisConstant := by
  let m := sqrt (1+sqrt 2)
  have hd := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hd' : 1 ≤ sqrt 2 := by nlinarith [sqrt_nonneg 2]
  have hm : 0 ≤ m := sqrt_nonneg _
  have hm₂ : m^2 = 1+sqrt 2 := sq_sqrt (by positivity)
  have fac (x : ℝ) : a₁ (x^2) = (1+sqrt 2-x^2)*(x^2+sqrt 2-1)/4 := by
    unfold a₁; linear_combination -hd / 4
  have best : p₁ z*phi z ≤ p₁ m*phi m := by
    rcases le_total z m with h | h
    · apply increasing (D := Icc 0 m) (convex_Icc ..) (fun x _ => dlead x) _ ⟨hz,h⟩ ⟨hm,le_rfl⟩ h
      intro x hx
      rw [fac]
      have : x^2 ≤ m^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ m+x by linarith [hx.1])]
      exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by nlinarith [sq_nonneg x]))
        (by norm_num)) (phi_pos _).le
    · apply decreasing (D := Ici m) (convex_Ici m) (fun x _ => dlead x) _ le_rfl h h
      intro x hx
      rw [fac]
      have h : m ≤ x := hx
      have : m^2 ≤ x^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ m+x by linarith)]
      have hprod := mul_nonpos_of_nonpos_of_nonneg (show 1+sqrt 2-x^2 ≤ 0 by linarith)
        (show 0 ≤ x^2+sqrt 2-1 by nlinarith [sq_nonneg x])
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hprod (by norm_num))
        (phi_pos _).le
  suffices h : 2*(p₁ m*phi m) = pinelisConstant by linarith
  have hpow : (m^3+m)^2 = 2*(7+5*sqrt 2) := by
    rw [show (m^3+m)^2 = m^2*(m^2+1)^2 by ring, hm₂]
    linear_combination (sqrt 2+5)*hd
  have hexp : exp (-(m^2)/2)^2 = (exp (1+sqrt 2))⁻¹ := by
    rw [sq, ← exp_add, show -(m^2)/2 + -(m^2)/2 = -(1+sqrt 2) by linarith, exp_neg]
  have hp : 0 ≤ 2*(p₁ m*phi m) := by unfold p₁; have := (phi_pos m).le; positivity
  have hk : 0 ≤ pinelisConstant := by unfold pinelisConstant; positivity
  have he : (2*(p₁ m*phi m))^2 = pinelisConstant^2 := by
    unfold p₁ pinelisConstant
    rw [phi_eq]
    simp only [mul_pow, div_pow, inv_pow, sq_sqrt (by positivity : 0 ≤ 2*Real.pi), hexp, hpow,
      sq_sqrt (by positivity : 0 ≤ (7+5*sqrt 2)/(Real.pi*exp (1+sqrt 2)))]
    field_simp; ring
  nlinarith

/--
Resolved true: Pinelis proves `(1/2) d_TV(t_p, Z) = d_Ko(t_p, Z) < C/p` for every real `p ≥ 4` with
`C = κ/2`, that is `d_TV(t_r, Z) < κ/r`. Source: AimPL: Stein's method and applications in
high-dimensional statistics, Section 1, Problem 1.25, https://aimpl.org/steinhd/1/; resolution: I.
Pinelis, Exact bounds on the closeness between the Student and standard normal distributions, ESAIM:
Probab. Stat. 19 (2015), 24-27 (full version arXiv:1101.3328), Proposition 1.1(i): (1/2) d_TV(p, q)
= d_Ko(p, q) for 0 < p < q ≤ ∞, with d_TV(p) = (1/2) ∫ |f_p − φ| (1.3); Theorem 1.2: for every real
p ≥ 4, (1/2) d_TV(p) = d_Ko(p) < C/p (1.6) with C = (1/4) √((7 + 5√2)/(π e^{1+√2})) = 0.158…, and
lim_{p→∞} p d_Ko(p) = C (1.8), 'so that the constant C is the best possible one in (1.6)',
https://doi.org/10.1051/ps/2014014.
-/
public theorem tvStudentNormalUpperBound_holds : tvStudentNormalUpperBound := by
  intro r hr
  obtain ⟨z,hz,h⟩ := tv_le_primitive hr
  have hr' : 0 < r := by linarith
  have hc := correction_neg hr hz
  have hs : 2 * primitive r z < 2*(p₁ z*phi z)/r := by
    have hp : 0 < 2*phi z := mul_pos (by norm_num) (phi_pos z)
    have hn := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp hc) (sq_pos_of_pos hr')
    unfold primitive
    field_simp at hn ⊢
    linarith only [hn]
  exact h.trans_lt (hs.trans_le (div_le_div_of_nonneg_right (peak z (by linarith [hz.1])) hr'.le))

end MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted
