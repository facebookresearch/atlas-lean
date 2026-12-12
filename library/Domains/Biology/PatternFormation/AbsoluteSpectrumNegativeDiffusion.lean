/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Absolute spectrum and the minimal speed of negative-diffusion logistic fronts

For the sign-changing-diffusivity logistic equation `U_t = (D(U)U_x)_x + λU(1−U)` with
`D(0) = D_i`, `D(1) = D_g`, `D_i > 4 D_g > 0`, and a travelling wave `û(z)`, `z = x − ct`, of
speed `c`, Y. Li, P. van Heijster, R. Marangell and M. J. Simpson desingularise the
linearisation into a regular operator whose far-field behaviour is governed by the constant
matrices

`A_±(Λ) = [[0, 1], [D_±(Λ − R'_±), −c]]`,  `(D_+, R'_+) = (D_i, λ)`, `(D_-, R'_-) = (D_g, −λ)`,

with eigenvalues `μ = (−c ± √(c² + 4 D_±(Λ − R'_±)))/2`. The boundary of the unweighted
essential spectrum is the set of `Λ` for which some `A_±(Λ)` has a purely imaginary
eigenvalue, and the absolute spectrum is the set where its two eigenvalues have equal real
part. Weighted spaces `H¹_ν` shift the dispersion curves; the right edge of the `±` branch in
`H¹_ν` is `D_± ν² − c ν + R'_±`. The results below take `λ > 0` and positive speeds `c`,
with the minimal speed `c* = 2√(λ D_i)`. For `0 < c < c*` the leading dispersion edge is positive
for every weight. The cited wave interpretation is for the desingularised fronts with `c > cβ`,
where `cβ = 2√(D'(β) R(β)) < c*` and `β` is the larger zero of `D`.

The identification of these matrix conditions with the essential spectrum of the
desingularised operator on `H¹_ν` is the standard far-field/Fredholm theory
(Kapitula–Promislow; Sandstede 2002); it is cited, not formalised. Everything below is stated
and proved in terms of the matrices `A_±(Λ)` and the dispersion curves they define.

## Main definitions

* `farFieldMatrix`: the matrices `A_±(Λ)`.
* `discriminant`, `eigenvalue`: `s² = c² + 4 D_±(Λ − R'_±)` and `μ = (−c ± s)/2`.
* `det_sub_farFieldMatrix`: the characteristic polynomial of `A_±(Λ)`.
* `essBoundary`: the parabola `Λ_±(k) = −D_± k² + i c k + R'_±` traced by the eigenvalue
  `i D_± k` (the purely imaginary eigenvalues of `A_±`).
* `absSpectrum`: the `Λ ∈ ℝ` with equal real parts of the two eigenvalues of `A_±(Λ)` — the
  closed half-line `Λ ≤ R'_± − c²/(4 D_±)`, as `equalRe_iff` shows.
* `weightedRightEdge`: `D_± ν² − c ν + R'_±`, the right edge of the `±` dispersion curve in
  `H¹_ν`.
* `minimalSpeed`: `c* = 2√(λ D_i)`.

The definitions make sense for all real parameters. Their descriptions as spectra, edges and speeds
are for the regime `D_i > 4 D_g > 0`, `λ > 0` (`Params.Admissible`).

## Main results

* `eigenvalue_isRoot`: `μ` solves the characteristic equation `μ² + cμ − D_±(Λ − R'_±) = 0`.
* `absSpectrum_eq`: the equal-real-part set is the closed half-line.
* `absolutelyUnstable_of_lt_minimalSpeed`, `exists_weight_of_minimalSpeed_lt`,
  `weightedEdge_neg_of_mem_interval`, `weightedRightEdge_true_ge`, `marginal_at_minimalSpeed`:
  the page's items 3–5 as dispersion-curve inequalities, with the corrected interval of (37)
  and the furthest weight `ν = c/(2 D_i)`.

## References

* Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, "Travelling wave solutions in a
  negative nonlinear diffusion–reaction model", *Journal of Mathematical Biology* 81 (2020),
  1495–1522, <https://doi.org/10.1007/s00285-020-01547-1>, Section 3, equations (33)–(37).
-/

open Complex Matrix

@[expose] public section

namespace Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion

/-- **Parameters of the spectral problem**: the far-field diffusivities `D_i` (at the `+∞`
state `0`) and `D_g` (at the `−∞` state `1`), the proliferation rate `λ`, and the wave speed
`c`. The structure puts no condition on them; the regime `D_i > 4 D_g > 0`, `λ > 0` is the separate
assumption `Params.Admissible`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3. -/
structure Params where
  /-- Diffusivity at the leading edge (the `0` state). -/
  Di : ℝ
  /-- Diffusivity at the trailing edge (the `1` state). -/
  Dg : ℝ
  /-- Proliferation rate. -/
  lam : ℝ
  /-- Wave speed. -/
  c : ℝ

namespace Params

variable (P : Params)

/-- The standing regime `λ > 0` and `D_i > 4 D_g > 0`. -/
structure Admissible : Prop where
  /-- Positive proliferation. -/
  lam_pos : 0 < P.lam
  /-- Positive grouped diffusivity. -/
  Dg_pos : 0 < P.Dg
  /-- The leading diffusivity dominates. -/
  Di_gt : 4 * P.Dg < P.Di

/-- The far-field diffusivity `D_+ = D_i` at `+∞`, `D_- = D_g` at `−∞`
(`true` selects the leading edge). -/
def farD (plus : Bool) : ℝ := if plus then P.Di else P.Dg

/-- The far-field reaction slope `R'_+ = λ` at `+∞`, `R'_- = −λ` at `−∞`. -/
def farR (plus : Bool) : ℝ := if plus then P.lam else -P.lam

/-- **The far-field matrix** `A_±(Λ) = [[0, 1], [D_±(Λ − R'_±), −c]]` of the desingularised
operator.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, equations (33)–(34). -/
noncomputable def farFieldMatrix (plus : Bool) (Λ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; (P.farD plus : ℂ) * (Λ - (P.farR plus : ℂ)), (-P.c : ℂ)]

/-- **The spectral discriminant** `s² = c² + 4 D_±(Λ − R'_±)` of the far-field matrix. -/
noncomputable def discriminant (plus : Bool) (Λ : ℂ) : ℂ :=
  (P.c : ℂ) ^ 2 + 4 * (P.farD plus : ℂ) * (Λ - (P.farR plus : ℂ))

/-- **An eigenvalue** `μ = (−c + sign·s)/2` of `A_±(Λ)`, where `s` is a square root of the
discriminant `discriminant plus Λ` and `sign ∈ {+1, −1}`. -/
noncomputable def eigenvalue (s sign : ℂ) : ℂ := (-(P.c : ℂ) + sign * s) / 2

/-- **The essential-spectrum boundary parabola** `Λ_±(k) = −D_± k² + i c k + R'_±`. For `D_± ≠ 0`
these are the values of `Λ` at which `A_±(Λ)` has the purely imaginary eigenvalue `i D_± k`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, the dispersion relation preceding (35). -/
noncomputable def essBoundary (plus : Bool) (k : ℝ) : ℂ :=
  (-(P.farD plus) * k ^ 2 + P.farR plus : ℝ) + (P.c * k : ℝ) * Complex.I

/-- **The absolute spectrum** of the `±` branch: the real `Λ` at which the two eigenvalues of
`A_±(Λ)` have equal real part, which for `D_± > 0` is the closed half-line
`Λ ≤ R'_± − c²/(4 D_±)`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
equations (35)–(36) (the source prints the open half-line; equal real parts give the closed
one, which includes the endpoint). -/
def absSpectrum (plus : Bool) : Set ℝ :=
  {Λ : ℝ | ∃ s : ℂ, s ^ 2 = P.discriminant plus (Λ : ℂ) ∧
    (P.eigenvalue s 1).re = (P.eigenvalue s (-1)).re}

/-- **The right edge of the `±` dispersion curve in the weighted space `H¹_ν`**,
`D_± ν² − c ν + R'_±`, for `D_± > 0`. (For `D_± < 0` the curve is unbounded to the right.)

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, equation (37) (the weighted far-field curves). -/
noncomputable def weightedRightEdge (plus : Bool) (ν : ℝ) : ℝ :=
  P.farD plus * ν ^ 2 - P.c * ν + P.farR plus

/-- **The weighted right edge over both branches**, `max(K₊^ν, K₋^ν)`, for `D_i` and `D_g` both
positive. -/
noncomputable def weightedEdge (ν : ℝ) : ℝ :=
  max (P.weightedRightEdge true ν) (P.weightedRightEdge false ν)

/-- **The minimal speed** `c* = 2√(λ D_i)`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3 (`c* = 2√(λ D_i)`). -/
noncomputable def minimalSpeed : ℝ := 2 * Real.sqrt (P.lam * P.Di)

/-- **The eigenvalue solves the characteristic equation** `μ² + c μ − D_±(Λ − R'_±) = 0`,
whenever `s` is a square root of the discriminant and `sign² = 1`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, the dispersion relation. -/
theorem eigenvalue_isRoot (plus : Bool) (Λ s sign : ℂ) (hs : s ^ 2 = P.discriminant plus Λ)
    (hsign : sign ^ 2 = 1) :
    (P.eigenvalue s sign) ^ 2 + (P.c : ℂ) * P.eigenvalue s sign
        - (P.farD plus : ℂ) * (Λ - (P.farR plus : ℂ)) = 0 := by
  have heq : s ^ 2 = (P.c : ℂ) ^ 2 + 4 * (P.farD plus : ℂ) * (Λ - (P.farR plus : ℂ)) := by
    rw [hs, discriminant]
  rw [eigenvalue]
  linear_combination (s ^ 2 / 4) * hsign + (1 / 4 : ℂ) * heq

/-- **The characteristic polynomial of the far-field matrix**:
`det(μ I − A_±(Λ)) = μ² + c μ − D_±(Λ − R'_±)`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, equations (33)–(34). -/
theorem det_sub_farFieldMatrix (plus : Bool) (Λ μ : ℂ) :
    (Matrix.scalar (Fin 2) μ - P.farFieldMatrix plus Λ).det
      = μ ^ 2 + (P.c : ℂ) * μ - (P.farD plus : ℂ) * (Λ - (P.farR plus : ℂ)) := by
  rw [farFieldMatrix, Matrix.det_fin_two]
  simp [Matrix.scalar_apply]
  ring

/-- **A purely imaginary eigenvalue puts `Λ` on the boundary parabola.** If `i T` is a root of
the characteristic polynomial of `A_±(Λ)` and `D_± ≠ 0`, then `Λ = Λ_±(T/D_±)`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, the dispersion relation preceding (35). -/
theorem eq_essBoundary_of_isRoot (plus : Bool) (Λ : ℂ) (T : ℝ) (hD : P.farD plus ≠ 0)
    (hroot : (Complex.I * T) ^ 2 + (P.c : ℂ) * (Complex.I * T)
      - (P.farD plus : ℂ) * (Λ - (P.farR plus : ℂ)) = 0) :
    Λ = P.essBoundary plus (T / P.farD plus) := by
  have hD' : (P.farD plus : ℂ) ≠ 0 := by exact_mod_cast hD
  have hΛ : Λ = (P.farR plus : ℂ) +
      ((Complex.I * T) ^ 2 + (P.c : ℂ) * (Complex.I * T)) / (P.farD plus : ℂ) := by
    field_simp at hroot ⊢
    linear_combination -hroot
  rw [hΛ, essBoundary]
  push_cast
  have hI : (Complex.I * (T : ℂ)) ^ 2 = -(T : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [hI]
  field_simp
  ring

/-- **The boundary parabola carries a purely imaginary eigenvalue.** The matrix
`A_±(Λ_±(k))` has the purely imaginary eigenvalue `i D_± k`:
`(i D_± k)² + c(i D_± k) − D_±(Λ_±(k) − R'_±) = 0`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, the dispersion relation. -/
theorem essBoundary_isRoot (plus : Bool) (k : ℝ) :
    (Complex.I * (P.farD plus : ℂ) * k) ^ 2 + (P.c : ℂ) * (Complex.I * (P.farD plus : ℂ) * k)
        - (P.farD plus : ℂ) * (P.essBoundary plus k - (P.farR plus : ℂ)) = 0 := by
  rw [essBoundary]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The equal-real-part condition** on the two eigenvalues of `A_±(Λ)`: there is a square
root `s` of the discriminant with `Re((−c + s)/2) = Re((−c − s)/2)`, which for `D_± > 0` happens
exactly when `Λ` is real and at most `R'_± − c²/(4 D_±)`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
equations (35)–(36). -/
theorem equalRe_iff (plus : Bool) (Λ : ℂ) (hD : 0 < P.farD plus) :
    (∃ s : ℂ, s ^ 2 = P.discriminant plus Λ ∧
        (P.eigenvalue s 1).re = (P.eigenvalue s (-1)).re) ↔
      Λ.im = 0 ∧ Λ.re ≤ P.farR plus - P.c ^ 2 / (4 * P.farD plus) := by
  have h4 : (0:ℝ) < 4 * P.farD plus := by linarith
  have hdre : (P.discriminant plus Λ).re
      = P.c ^ 2 + 4 * P.farD plus * (Λ.re - P.farR plus) := by
    simp [discriminant, Complex.add_re, Complex.mul_re, Complex.sub_re, pow_two]
  have hdim : (P.discriminant plus Λ).im = 4 * P.farD plus * Λ.im := by
    simp [discriminant, Complex.add_im, Complex.mul_im, Complex.sub_im, pow_two]
  constructor
  · rintro ⟨s, hs, hre⟩
    have hs0 : s.re = 0 := by
      simp only [eigenvalue, Complex.div_re, Complex.add_re, Complex.neg_re,
        Complex.mul_re, Complex.one_re, Complex.one_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.neg_im] at hre
      norm_num at hre
      linarith
    have hsqre : (s ^ 2).re = -(s.im ^ 2) := by
      simp [pow_two, Complex.mul_re, hs0]
    have hsqim : (s ^ 2).im = 0 := by
      simp [pow_two, Complex.mul_im, hs0]
    refine ⟨?_, ?_⟩
    · have him0 := congrArg Complex.im hs
      rw [hsqim, hdim] at him0
      rcases mul_eq_zero.mp him0.symm with h | h
      · exact absurd h (by positivity)
      · exact h
    · have hc := congrArg Complex.re hs
      rw [hsqre, hdre] at hc
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h4]
      nlinarith [sq_nonneg s.im, hc]
  · rintro ⟨him, hre⟩
    have hle : P.c ^ 2 + 4 * P.farD plus * (Λ.re - P.farR plus) ≤ 0 := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h4] at hre
      nlinarith [hre]
    set d : ℝ := -(P.c ^ 2 + 4 * P.farD plus * (Λ.re - P.farR plus)) with hd
    have hdnn : 0 ≤ d := by rw [hd]; linarith
    refine ⟨Complex.I * (Real.sqrt d : ℂ), ?_, ?_⟩
    · have hsq : (Complex.I * (Real.sqrt d : ℂ)) ^ 2 = ((-d : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hdnn]
        push_cast; ring
      rw [hsq]
      apply Complex.ext
      · rw [hdre]
        simp only [Complex.ofReal_re, hd]
        ring
      · rw [hdim, him]
        simp
    · simp [eigenvalue, Complex.add_re, Complex.mul_re]

/-- **For `D_± > 0` the absolute spectrum is the closed half-line** `Λ ≤ R'_± − c²/(4 D_±)`, by
`equalRe_iff`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
equations (35)–(36) (which print the half-line open). -/
theorem absSpectrum_eq (plus : Bool) (hD : 0 < P.farD plus) :
    P.absSpectrum plus = {Λ : ℝ | Λ ≤ P.farR plus - P.c ^ 2 / (4 * P.farD plus)} := by
  ext Λ
  rw [absSpectrum, Set.mem_ofPred_eq, Set.mem_ofPred_eq, P.equalRe_iff plus (Λ : ℂ) hD]
  simp

/-- **The leading boundary parabola has value `λ` at `k = 0`.**

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, item 1. -/
@[simp] theorem essBoundary_plus_zero : P.essBoundary true 0 = (P.lam : ℂ) := by
  simp [essBoundary, farD, farR]

/-- **The trailing absolute spectrum lies in the open left half-line** for admissible
parameters: `σ⁻_abs ⊆ (−∞, 0)`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
item 2 (`σ⁻_abs` always in the open left half-plane). -/
theorem absSpectrum_false_subset (hP : P.Admissible) :
    P.absSpectrum false ⊆ Set.Iio 0 := by
  have hDg : 0 < P.Dg := hP.Dg_pos
  have hD : 0 < P.farD false := hDg
  rw [P.absSpectrum_eq false hD]
  intro Λ hΛ
  have h1 : 0 ≤ P.c ^ 2 / (4 * P.Dg) := by positivity
  have hmem : Λ ≤ -P.lam - P.c ^ 2 / (4 * P.Dg) := hΛ
  simp only [Set.mem_Iio]; nlinarith [hP.lam_pos, h1, hmem]

/-- **The leading (closed) absolute spectrum lies in the closed left half-line exactly when
`λ ≤ c²/(4 D_i)`**, for admissible parameters (`λ > 0` and `D_i > 4 D_g > 0`). The source excludes
the endpoint `λ − c²/(4 D_i)`, whereas the equal-real-part set here includes it, so the
characterisation is `⊆ (−∞, 0]`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
item 2 and equation (35). -/
theorem absSpectrum_true_subset_iff (hP : P.Admissible) :
    P.absSpectrum true ⊆ Set.Iic 0 ↔ P.lam ≤ P.c ^ 2 / (4 * P.Di) := by
  have hDi : 0 < P.Di := by linarith [hP.Di_gt, hP.Dg_pos]
  have hfR : P.farR true = P.lam := rfl
  have hfD : P.farD true = P.Di := rfl
  rw [P.absSpectrum_eq true (by rw [hfD]; exact hDi), hfR, hfD]
  constructor
  · intro h
    have h2 := h (show P.lam - P.c ^ 2 / (4 * P.Di) ≤ P.lam - P.c ^ 2 / (4 * P.Di) from le_rfl)
    rw [Set.mem_Iic] at h2; linarith
  · intro h Λ hΛ
    have hΛ' : Λ ≤ P.lam - P.c ^ 2 / (4 * P.Di) := hΛ
    rw [Set.mem_Iic]; linarith

/-- **The leading dispersion edge is positive below the minimal speed** (item 3). For admissible
parameters (`λ > 0` and `D_i > 4 D_g > 0`) and `0 < c < c*` the leading dispersion curve meets the
**open** right half-plane in every weighted space: `K₊^ν > 0` for every weight `ν`, so
`weightedEdge > 0` — strictly, as the theorem states.

The identification of this with absolute instability is for the desingularised fronts, which the
source has for `c > cβ`; it is the far-field theory (Kapitula–Promislow; Sandstede 2002), cited, not
formalised.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, "Travelling wave solutions in
a negative nonlinear diffusion–reaction model", *Journal of Mathematical Biology* 81 (2020),
1495–1522, https://doi.org/10.1007/s00285-020-01547-1, Section 3, item 3. -/
theorem absolutelyUnstable_of_lt_minimalSpeed (hP : P.Admissible) (hc : 0 < P.c)
    (hlt : P.c < P.minimalSpeed) : ∀ ν : ℝ, 0 < P.weightedEdge ν := by
  intro ν
  have hDi : 0 < P.Di := by linarith [hP.Di_gt, hP.Dg_pos]
  have hmsq : P.minimalSpeed ^ 2 = 4 * (P.lam * P.Di) := by
    rw [minimalSpeed, mul_pow, Real.sq_sqrt (mul_nonneg hP.lam_pos.le hDi.le)]; ring
  have hcsq : P.c ^ 2 < 4 * P.lam * P.Di := by nlinarith [hlt, hmsq, P.minimalSpeed]
  -- discriminant of D_i ν² − c ν + λ is c² − 4 λ D_i < 0, so the quadratic is always positive
  have heplus : P.weightedRightEdge true ν = P.Di * ν ^ 2 - P.c * ν + P.lam := rfl
  have hpos : 0 < P.weightedRightEdge true ν := by
    rw [heplus]; nlinarith [sq_nonneg (2 * P.Di * ν - P.c), hcsq, hDi]
  calc (0:ℝ) < P.weightedRightEdge true ν := hpos
    _ ≤ P.weightedEdge ν := le_max_left _ _

/-- **Weighted stability above the minimal speed** (item 4). For admissible parameters (`λ > 0` and
`D_i > 4 D_g > 0`) and `c > c*` the weight `ν = c/(2 D_i)` moves the leading right edge to
`λ − c²/(4 D_i) < 0`, and both edges are then negative there, so `weightedEdge < 0`.

The source's interval (37) around this weight is misprinted (its upper endpoint should be
`(c + √(c² − (c*)²))/(2 D_i)`); the page inherits the misprint, reported as issue #45141. The
weight `ν = c/(2 D_i)` is interior to the corrected interval and witnesses the strict
inequality.

The case `c = c*` belongs to `marginal_at_minimalSpeed`, not here: the source's "`c ≥ c*`"
fails at equality, where the interval is empty.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, "Travelling wave solutions in
a negative nonlinear diffusion–reaction model", *Journal of Mathematical Biology* 81 (2020),
1495–1522, https://doi.org/10.1007/s00285-020-01547-1, Section 3, equation (37) corrected. -/
theorem exists_weight_of_minimalSpeed_lt (hP : P.Admissible) (hc : P.minimalSpeed < P.c) :
    P.weightedEdge (P.c / (2 * P.Di)) < 0 ∧
      P.weightedRightEdge true (P.c / (2 * P.Di)) = P.lam - P.c ^ 2 / (4 * P.Di) := by
  have hDi : 0 < P.Di := by linarith [hP.Di_gt, hP.Dg_pos]
  have hDg : 0 < P.Dg := hP.Dg_pos
  have hm : 0 ≤ P.minimalSpeed := by rw [minimalSpeed]; positivity
  have hcpos : 0 < P.c := lt_of_le_of_lt hm hc
  have hmsq : P.minimalSpeed ^ 2 = 4 * (P.lam * P.Di) := by
    rw [minimalSpeed, mul_pow, Real.sq_sqrt (mul_nonneg hP.lam_pos.le hDi.le)]; ring
  have hcsq : 4 * (P.lam * P.Di) < P.c ^ 2 := by nlinarith [hc, hm]
  have hDine : (P.Di : ℝ) ≠ 0 := ne_of_gt hDi
  have hval : P.weightedRightEdge true (P.c / (2 * P.Di)) = P.lam - P.c ^ 2 / (4 * P.Di) := by
    have : P.weightedRightEdge true (P.c / (2 * P.Di))
        = P.Di * (P.c / (2 * P.Di)) ^ 2 - P.c * (P.c / (2 * P.Di)) + P.lam := rfl
    rw [this]; field_simp; ring
  refine ⟨?_, hval⟩
  have hplus : P.weightedRightEdge true (P.c / (2 * P.Di)) < 0 := by
    rw [hval, sub_neg, lt_div_iff₀ (by positivity)]; nlinarith [hcsq]
  have hminus : P.weightedRightEdge false (P.c / (2 * P.Di)) < 0 := by
    have hval2 : P.weightedRightEdge false (P.c / (2 * P.Di))
        = P.Dg * (P.c / (2 * P.Di)) ^ 2 - P.c * (P.c / (2 * P.Di)) - P.lam := rfl
    rw [hval2]
    have hDgDi : P.Dg < P.Di := by linarith [hP.Di_gt, hP.Dg_pos]
    have hexp : P.Dg * (P.c / (2 * P.Di)) ^ 2 - P.c * (P.c / (2 * P.Di))
        = (P.Dg * P.c ^ 2 - 2 * P.Di * P.c ^ 2) / (4 * P.Di ^ 2) := by
      field_simp
      ring
    rw [hexp]
    have hnum : P.Dg * P.c ^ 2 - 2 * P.Di * P.c ^ 2 < 0 := by
      nlinarith [hcpos, hDgDi, hDi, hDg, sq_nonneg P.c, mul_pos hcpos hcpos]
    have hden : (0 : ℝ) < 4 * P.Di ^ 2 := by positivity
    have hdivneg := div_neg_of_neg_of_pos hnum hden
    linarith [hP.lam_pos]
  rw [weightedEdge, max_lt_iff]; exact ⟨hplus, hminus⟩

/-- **The corrected weight interval of (37)**: for admissible parameters (`λ > 0` and
`D_i > 4 D_g > 0`) and `c > c*`, **every** weight `ν` strictly between `(c − √(c² − (c*)²))/(2 D_i)`
and `(c + √(c² − (c*)²))/(2 D_i)` makes both weighted dispersion edges negative.

These are the roots of the leading quadratic `K₊^ν = D_i ν² − c ν + λ`; the source's equation
(37) misprints the upper endpoint, and the page inherits it (issue #45141). The weight
`ν = c/(2 D_i)` of `exists_weight_of_minimalSpeed_lt` is the midpoint.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, "Travelling wave solutions in
a negative nonlinear diffusion–reaction model", *Journal of Mathematical Biology* 81 (2020),
1495–1522, https://doi.org/10.1007/s00285-020-01547-1, Section 3, equation (37) corrected. -/
theorem weightedEdge_neg_of_mem_interval (hP : P.Admissible) (hc : P.minimalSpeed < P.c)
    {ν : ℝ}
    (hlo : (P.c - Real.sqrt (P.c ^ 2 - P.minimalSpeed ^ 2)) / (2 * P.Di) < ν)
    (hhi : ν < (P.c + Real.sqrt (P.c ^ 2 - P.minimalSpeed ^ 2)) / (2 * P.Di)) :
    P.weightedEdge ν < 0 := by
  have hDi : 0 < P.Di := by linarith [hP.Di_gt, hP.Dg_pos]
  have hDg : 0 < P.Dg := hP.Dg_pos
  have hm : 0 ≤ P.minimalSpeed := by rw [minimalSpeed]; positivity
  have hmsq : P.minimalSpeed ^ 2 = 4 * (P.lam * P.Di) := by
    rw [minimalSpeed, mul_pow, Real.sq_sqrt (mul_nonneg hP.lam_pos.le hDi.le)]; ring
  have hdisc : 0 ≤ P.c ^ 2 - P.minimalSpeed ^ 2 := by nlinarith [hc, hm]
  have hs : Real.sqrt (P.c ^ 2 - P.minimalSpeed ^ 2) ^ 2 = P.c ^ 2 - P.minimalSpeed ^ 2 :=
    Real.sq_sqrt hdisc
  set s := Real.sqrt (P.c ^ 2 - P.minimalSpeed ^ 2) with hsdef
  have hlo' : P.c - s < 2 * P.Di * ν := by
    rw [div_lt_iff₀ (by positivity)] at hlo; linarith
  have hhi' : 2 * P.Di * ν < P.c + s := by
    rw [lt_div_iff₀ (by positivity)] at hhi; linarith
  -- 4 D_i K₊ = (2 D_i ν − c)² − s², negative strictly between the roots
  have hplus : P.weightedRightEdge true ν < 0 := by
    have hexp : P.weightedRightEdge true ν = P.Di * ν ^ 2 - P.c * ν + P.lam := rfl
    rw [hexp]
    nlinarith [hlo', hhi', hs, hmsq, hDi]
  have hminus : P.weightedRightEdge false ν < 0 := by
    have hexp : P.weightedRightEdge false ν = P.Dg * ν ^ 2 - P.c * ν - P.lam := rfl
    have hexp2 : P.weightedRightEdge true ν = P.Di * ν ^ 2 - P.c * ν + P.lam := rfl
    rw [hexp]
    rw [hexp2] at hplus
    nlinarith [hplus, hP.lam_pos, hP.Di_gt, hDg, sq_nonneg ν]
  rw [weightedEdge, max_lt_iff]; exact ⟨hplus, hminus⟩

/-- **The weight `ν = c/(2 D_i)` moves the leading edge furthest**: for admissible
parameters (`λ > 0` and `D_i > 4 D_g > 0`) and every `ν`,
`λ − c²/(4 D_i) ≤ K₊^ν` (completing the square). That the bound is attained at
`ν = c/(2 D_i)` is the second conjunct of `exists_weight_of_minimalSpeed_lt`, and at the
minimal speed `marginal_at_minimalSpeed` gives the value `0` there.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, equation (37). -/
theorem weightedRightEdge_true_ge (hP : P.Admissible) (ν : ℝ) :
    P.lam - P.c ^ 2 / (4 * P.Di) ≤ P.weightedRightEdge true ν := by
  have hDi : 0 < P.Di := by linarith [hP.Di_gt, hP.Dg_pos]
  have hval : P.weightedRightEdge true ν = P.Di * ν ^ 2 - P.c * ν + P.lam := rfl
  rw [hval]
  have hdiv : P.c ^ 2 / (4 * P.Di) * (4 * P.Di) = P.c ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith [sq_nonneg (2 * P.Di * ν - P.c), hDi, hdiv]

/-- **Marginal stability at the minimal speed** (item 5). For admissible parameters (`λ > 0` and
`D_i > 4 D_g > 0`) and `c = c*` the leading right edge is `0` at the best weight `ν = c*/(2 D_i)`,
and no weight makes it negative: for every `ν`, `K₊^ν ≥ 0`.

The identification with marginal spectral stability is the far-field theory, cited, not
formalised.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, "Travelling wave solutions in
a negative nonlinear diffusion–reaction model", *Journal of Mathematical Biology* 81 (2020),
1495–1522, https://doi.org/10.1007/s00285-020-01547-1, Section 3, item 5. -/
theorem marginal_at_minimalSpeed (hP : P.Admissible) (hc : P.c = P.minimalSpeed) :
    (∀ ν : ℝ, 0 ≤ P.weightedRightEdge true ν) ∧
      P.weightedRightEdge true (P.c / (2 * P.Di)) = 0 := by
  have hDi : 0 < P.Di := by linarith [hP.Di_gt, hP.Dg_pos]
  have hDine : (P.Di : ℝ) ≠ 0 := ne_of_gt hDi
  have hmsq : P.c ^ 2 = 4 * (P.lam * P.Di) := by
    rw [hc, minimalSpeed, mul_pow, Real.sq_sqrt (mul_nonneg hP.lam_pos.le hDi.le)]; ring
  constructor
  · intro ν
    have : P.weightedRightEdge true ν = P.Di * ν ^ 2 - P.c * ν + P.lam := rfl
    rw [this]; nlinarith [sq_nonneg (2 * P.Di * ν - P.c), hmsq, hDi]
  · have : P.weightedRightEdge true (P.c / (2 * P.Di))
        = P.Di * (P.c / (2 * P.Di)) ^ 2 - P.c * (P.c / (2 * P.Di)) + P.lam := rfl
    rw [this]; field_simp; nlinarith [hmsq]

end Params

end Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion
