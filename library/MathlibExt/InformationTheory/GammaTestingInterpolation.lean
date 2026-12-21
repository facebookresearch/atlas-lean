/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace InformationTheory

open ProbabilityTheory MeasureTheory Real

private lemma gamma_log_form {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    log (gammaPDFReal a r x) = a * log r - log (Gamma a) + (a-1) * log x - r*x := by
  rw [gammaPDFReal, ite_eq_left hx.le,
    log_mul (mul_pos (div_pos (rpow_pos_of_pos hr _) (Gamma_pos_of_pos ha))
      (rpow_pos_of_pos hx _)).ne' (exp_ne_zero _),
    log_mul (div_pos (rpow_pos_of_pos hr _) (Gamma_pos_of_pos ha)).ne' (rpow_pos_of_pos hx _).ne',
    log_div (rpow_pos_of_pos hr _).ne' (Gamma_pos_of_pos ha).ne',log_rpow hr,log_rpow hx,log_exp]
  ring

/-- **Interpolating two gamma likelihoods geometrically gives another gamma law.**
Take gamma laws on the real half-line with shapes $a,b>0$ and rates $r,s>0$. For $0\le t\le1$,
let $h=(1-t)a+tb$ and $u=(1-t)r+ts$. The density proportional to $f_{a,r}^{1-t}f_{b,s}^t$
has shape $h$ and rate $u$. Its unnormalized integral is
$Z=\Gamma(h)u^{-h}(r^a/\Gamma(a))^{1-t}(s^b/\Gamma(b))^t$. The density identity holds
Lebesgue-almost everywhere, including parameter endpoints under real-power conventions.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.18(c), (III.4)–(III.5), p. 333, asks to identify the
geodesic for an exponential law and a gamma law of unit rate. The two-shape, two-rate density
identity and its normalizing integral are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gamma_testing_interpolation (a b r s t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) (ht : t ∈ Set.Icc 0 1) :
    let h := (1-t)*a+t*b
    let u := (1-t)*r+t*s
    let w := fun x => gammaPDFReal a r x ^ (1-t) * gammaPDFReal b s x ^ t
    let Z := Gamma h / u^h * (r^a / Gamma a)^(1-t) * (s^b / Gamma b)^t
    0 < Z ∧ (∫ x, w x) = Z ∧ (fun x => w x / Z) =ᵐ[volume] gammaPDFReal h u := by
  intro h u w Z
  have pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < (1-t)*x+t*y := by
    rcases ht.1.eq_or_lt with z|z
    · simp [← z,hx]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos z hy)
  have hp := pos ha hb; have up := pos hr hs
  have A := div_pos (rpow_pos_of_pos hr a) (Gamma_pos_of_pos ha)
  have B := div_pos (rpow_pos_of_pos hs b) (Gamma_pos_of_pos hb)
  have C := div_pos (Gamma_pos_of_pos hp) (rpow_pos_of_pos up h)
  have zp : 0 < Z := mul_pos (mul_pos C (rpow_pos_of_pos A _)) (rpow_pos_of_pos B _)
  have e : w =ᵐ[volume] fun x => Z * gammaPDFReal h u x := by
    have nz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [nz] with x hx
    rcases lt_or_gt_of_ne hx with neg|xp
    · dsimp only [w];simp only [gammaPDFReal,ite_eq_right (not_le.mpr neg),mul_zero]
      by_cases z : t=0
      · simp [z]
      · simp [zero_rpow z]
    · have p := gammaPDFReal_pos ha hr xp;have q := gammaPDFReal_pos hb hs xp
      have v := gammaPDFReal_pos hp up xp
      apply log_injOn_pos (mul_pos (rpow_pos_of_pos p _) (rpow_pos_of_pos q _)) (mul_pos zp v)
      change log (gammaPDFReal a r x ^ (1-t) * gammaPDFReal b s x ^ t) =
        log (Z * gammaPDFReal h u x)
      rw [log_mul (rpow_pos_of_pos p _).ne' (rpow_pos_of_pos q _).ne',
        log_mul zp.ne' v.ne',log_rpow p,log_rpow q,gamma_log_form ha hr xp,
        gamma_log_form hb hs xp,gamma_log_form hp up xp]
      dsimp only [Z];rw [log_mul (mul_pos C (rpow_pos_of_pos A _)).ne' (rpow_pos_of_pos B _).ne',
        log_mul C.ne' (rpow_pos_of_pos A _).ne',log_rpow B,log_rpow A,
        log_div (Gamma_pos_of_pos hp).ne' (rpow_pos_of_pos up h).ne',log_rpow up,
        log_div (rpow_pos_of_pos hr a).ne' (Gamma_pos_of_pos ha).ne',log_rpow hr,
        log_div (rpow_pos_of_pos hs b).ne' (Gamma_pos_of_pos hb).ne',log_rpow hs]
      dsimp only [h,u];ring
  have one : ∫ x, gammaPDFReal h u x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg hp up))
      (measurable_gammaPDFReal _ _).aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_gammaPDF_eq_one hp up)
  refine ⟨zp,?_,?_⟩
  · rw [integral_congr_ae e,integral_const_mul,one,mul_one]
  · filter_upwards [e] with x hx;rw [hx];field_simp

end InformationTheory
