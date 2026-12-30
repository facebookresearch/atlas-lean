/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.WaveImaginaryBoundaryEnergy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for energy conservation on the half-line

* A constant `u` satisfies every hypothesis for every `α`; its energy is `0` at every time.
* The standing wave `u (x, t) = cos x · cos (c t)` satisfies the Neumann law (`α = 0`); the
  theorem gives one energy at every time.
* The Neumann case `α = 0` of the page theorem, for a general solution.
* For `c = 1` and `α = 1`, the incoming and reflected waves `e^{i (x - t)} + i e^{-i (x + t)}`
  satisfy `u_x(0, t) = i u_t(0, t)` with neither trace zero; the theorem gives one energy at every
  time.
-/

@[expose] public section

open Set MathlibExt.Analysis.PDE.HalfLineWaveImaginaryBoundary
open scoped ENNReal

namespace MathlibExtTest.Analysis.PDE.WaveImaginaryBoundaryEnergy

/-! A constant solution -/

/-- A constant has energy `0` at every time. -/
example (c : ℝ) (z : ℂ) (t : ℝ) : halfLineWaveEnergy c (fun _ ↦ z) t = 0 := by
  simp [halfLineWaveEnergy]

/-- A constant satisfies all the hypotheses, for every real `α`, over every open interval. -/
example {c α : ℝ} (hc : 0 < c) (z : ℂ) {J : Set ℝ} (hJo : IsOpen J) (hJ : J.OrdConnected)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (t : ℝ) (ht : t ∈ J) :
    halfLineWaveEnergy c (fun _ ↦ z) t = halfLineWaveEnergy c (fun _ ↦ z) t₀ ∧
      halfLineWaveEnergy c (fun _ ↦ z) t < ⊤ :=
  halfLineWaveEnergy_eq_of_lt_top (α := α) hc hJo hJ contDiffOn_const contDiffOn_const
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp) ht₀ (by simp [halfLineWaveEnergy]) t ht

/-! A standing wave with the Neumann law -/

/-- The standing wave `cos x · cos (c t)`. -/
noncomputable def standingWave (c : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((Real.cos p.1 * Real.cos (c * p.2) : ℝ) : ℂ)

/-- The standing wave is smooth. -/
theorem contDiff_standingWave (c : ℝ) : ContDiff ℝ 2 (standingWave c) :=
  Complex.ofRealCLM.contDiff.comp
    ((Real.contDiff_cos.comp contDiff_fst).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)))

/-- The time derivative of the standing wave. -/
theorem deriv_t_standingWave (c x : ℝ) :
    (fun s ↦ deriv (fun s' ↦ standingWave c (x, s')) s) =
      fun s ↦ ((-(c * (Real.cos x * Real.sin (c * s))) : ℝ) : ℂ) := by
  funext s
  have h : HasDerivAt (fun s' : ℝ ↦ Real.cos x * Real.cos (c * s'))
      (Real.cos x * (-Real.sin (c * s) * c)) s :=
    ((Real.hasDerivAt_cos (c * s)).comp s ((hasDerivAt_id s).const_mul c |>.congr_deriv
      (mul_one c))).const_mul (Real.cos x)
  rw [show (fun s' ↦ standingWave c (x, s')) = fun s' : ℝ ↦
    ((Real.cos x * Real.cos (c * s') : ℝ) : ℂ) from rfl, h.ofReal_comp.deriv]
  push_cast
  ring

/-- The space derivative of the standing wave. -/
theorem deriv_x_standingWave (c t : ℝ) :
    (fun y ↦ deriv (fun y' ↦ standingWave c (y', t)) y) =
      fun y ↦ ((-(Real.sin y * Real.cos (c * t)) : ℝ) : ℂ) := by
  funext y
  have h : HasDerivAt (fun y' : ℝ ↦ Real.cos y' * Real.cos (c * t))
      (-Real.sin y * Real.cos (c * t)) y :=
    (Real.hasDerivAt_cos y).mul_const _
  rw [show (fun y' ↦ standingWave c (y', t)) = fun y' : ℝ ↦
    ((Real.cos y' * Real.cos (c * t) : ℝ) : ℂ) from rfl, h.ofReal_comp.deriv]
  push_cast
  ring

/-- The standing wave solves `u_tt = c² u_xx`. -/
theorem standingWave_wave (c : ℝ) (x t : ℝ) :
    deriv (fun s ↦ deriv (fun s' ↦ standingWave c (x, s')) s) t =
      c ^ 2 * deriv (fun y ↦ deriv (fun y' ↦ standingWave c (y', t)) y) x := by
  rw [deriv_t_standingWave, deriv_x_standingWave]
  have h1 : HasDerivAt (fun s : ℝ ↦ -(c * (Real.cos x * Real.sin (c * s))))
      (-(c * (Real.cos x * (Real.cos (c * t) * c)))) t :=
    (((Real.hasDerivAt_sin (c * t)).comp t ((hasDerivAt_id t).const_mul c |>.congr_deriv
      (mul_one c))).const_mul (Real.cos x) |>.const_mul c).neg
  have h2 : HasDerivAt (fun y : ℝ ↦ -(Real.sin y * Real.cos (c * t)))
      (-(Real.cos x * Real.cos (c * t))) x :=
    ((Real.hasDerivAt_sin x).mul_const _).neg
  rw [h1.ofReal_comp.deriv, h2.ofReal_comp.deriv]
  push_cast
  ring

/-- The standing wave satisfies the Neumann law `u_x(0, t) = 0`, the case `α = 0`. -/
theorem standingWave_neumann (c t : ℝ) :
    derivWithin (fun y ↦ standingWave c (y, t)) (Ici 0) 0 =
      Complex.I * (0 : ℝ) * deriv (fun s ↦ standingWave c (0, s)) t := by
  have h : HasDerivAt (fun y : ℝ ↦ Real.cos y * Real.cos (c * t))
      (-Real.sin 0 * Real.cos (c * t)) 0 :=
    (Real.hasDerivAt_cos 0).mul_const _
  rw [show (fun y ↦ standingWave c (y, t)) = fun y : ℝ ↦
      ((Real.cos y * Real.cos (c * t) : ℝ) : ℂ) from rfl,
    h.ofReal_comp.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) 0 self_mem_Ici)]
  simp

/-- The standing wave has one energy, finite or not, at every time. -/
example {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    halfLineWaveEnergy c (standingWave c) t = halfLineWaveEnergy c (standingWave c) s :=
  halfLineWaveEnergy_eq_of_mem (α := 0) hc isOpen_univ ordConnected_univ
    (contDiff_standingWave c).contDiffOn ((contDiff_standingWave c).contDiffOn.of_le one_le_two)
    (fun x _ t _ ↦ standingWave_wave c x t) (fun t _ ↦ standingWave_neumann c t)
    (mem_univ s) (mem_univ t)

/-! The Neumann case of the page theorem -/

/-- For `α = 0` the boundary law is `u_x(0, t) = 0`, and the page theorem applies. -/
example {c : ℝ} (hc : 0 < c) {J : Set ℝ} (hJo : IsOpen J) (hJ : J.OrdConnected)
    {u : ℝ × ℝ → ℂ} (hu2 : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ J)) (hu1 : ContDiffOn ℝ 1 u (Ici 0 ×ˢ J))
    (hwave : ∀ x > 0, ∀ t ∈ J, deriv (fun s ↦ deriv (fun s' ↦ u (x, s')) s) t =
      c ^ 2 * deriv (fun y ↦ deriv (fun y' ↦ u (y', t)) y) x)
    (hneu : ∀ t ∈ J, derivWithin (fun y ↦ u (y, t)) (Ici 0) 0 = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hfin : halfLineWaveEnergy c u t₀ < ⊤) (t : ℝ) (ht : t ∈ J) :
    halfLineWaveEnergy c u t = halfLineWaveEnergy c u t₀ :=
  (halfLineWaveEnergy_eq_of_lt_top (α := 0) hc hJo hJ hu2 hu1 hwave
    (fun t ht ↦ by simpa using hneu t ht) ht₀ hfin t ht).1

/-! An imaginary boundary law, `α = 1`, `c = 1` -/

/-- An incoming and a reflected wave, `u (x, t) = e^{i (x - t)} + i e^{-i (x + t)}`. -/
noncomputable def twoWaves (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (p.1 - p.2)) + Complex.I * Complex.exp (-Complex.I * (p.1 + p.2))

/-- `twoWaves` is smooth. -/
theorem contDiff_twoWaves : ContDiff ℝ 2 twoWaves := by
  have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ ((p.1 : ℂ) - p.2) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).sub
      (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ ((p.1 : ℂ) + p.2) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  exact ((contDiff_const.mul h1).cexp).add (contDiff_const.mul ((contDiff_const.mul h2).cexp))

/-- `twoWaves` solves `u_tt = u_xx` (`c = 1`) and satisfies the boundary law with `α = 1`; its
traces `u_t(0, t) = (1 - i) e^{-i t}` and `u_x(0, t) = (1 + i) e^{-i t}` do not vanish. -/
theorem twoWaves_facts :
    (∀ x t : ℝ, deriv (fun s ↦ deriv (fun s' ↦ twoWaves (x, s')) s) t =
      ((1 : ℝ) : ℂ) ^ 2 * deriv (fun y ↦ deriv (fun y' ↦ twoWaves (y', t)) y) x) ∧
    (∀ t : ℝ, derivWithin (fun y ↦ twoWaves (y, t)) (Ici 0) 0 =
      Complex.I * ((1 : ℝ) : ℂ) * deriv (fun s ↦ twoWaves (0, s)) t) ∧
    (∀ t : ℝ, deriv (fun s ↦ twoWaves (0, s)) t ≠ 0 ∧
      derivWithin (fun y ↦ twoWaves (y, t)) (Ici 0) 0 ≠ 0) := by
  -- derivatives of `r ↦ e^{a (b + σ r)}`
  have hE : ∀ (a b σ : ℂ) (r : ℝ), HasDerivAt (fun r : ℝ ↦ Complex.exp (a * (b + σ * r)))
      (a * σ * Complex.exp (a * (b + σ * r))) r := fun a b σ r ↦ by
    have h : HasDerivAt (fun r : ℝ ↦ a * (b + σ * (r : ℂ))) (a * σ) r := by
      simpa using (((hasDerivAt_id r).ofReal_comp).const_mul σ |>.const_add b).const_mul a
    simpa [mul_comm] using h.cexp
  set I := Complex.I
  -- the slices, written with `e^{a (b + σ r)}`
  have hts : ∀ x : ℝ, (fun s : ℝ ↦ twoWaves (x, s)) = fun s : ℝ ↦
      Complex.exp (I * (x + (-1) * s)) + I * Complex.exp (-I * (x + 1 * s)) := fun x ↦ by
    funext s; simp [twoWaves, I, sub_eq_add_neg]
  have hxs : ∀ t : ℝ, (fun y : ℝ ↦ twoWaves (y, t)) = fun y : ℝ ↦
      Complex.exp (I * (-t + 1 * y)) + I * Complex.exp (-I * (t + 1 * y)) := fun t ↦ by
    funext y; simp only [twoWaves, I]; ring_nf
  -- first derivatives
  have hdt : ∀ x s : ℝ, HasDerivAt (fun s : ℝ ↦ twoWaves (x, s))
      (-I * Complex.exp (I * (x + (-1) * s)) + Complex.exp (-I * (x + 1 * s))) s := fun x s ↦ by
    rw [hts]
    have := (hE I x (-1) s).add ((hE (-I) x 1 s).const_mul I)
    convert this using 1
    simp only [I]; ring_nf; simp [Complex.I_sq]
  have hdx : ∀ t y : ℝ, HasDerivAt (fun y : ℝ ↦ twoWaves (y, t))
      (I * Complex.exp (I * (-t + 1 * y)) + Complex.exp (-I * (t + 1 * y))) y := fun t y ↦ by
    rw [hxs]
    have := (hE I (-t) 1 y).add ((hE (-I) t 1 y).const_mul I)
    convert this using 1
    simp only [I]; ring_nf; simp [Complex.I_sq]
  refine ⟨fun x t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have e1 : (fun s ↦ deriv (fun s' ↦ twoWaves (x, s')) s) = fun s : ℝ ↦
        -I * Complex.exp (I * (x + (-1) * s)) + Complex.exp (-I * (x + 1 * s)) :=
      funext fun s ↦ (hdt x s).deriv
    have e2 : (fun y ↦ deriv (fun y' ↦ twoWaves (y', t)) y) = fun y : ℝ ↦
        I * Complex.exp (I * (-t + 1 * y)) + Complex.exp (-I * (t + 1 * y)) :=
      funext fun y ↦ (hdx t y).deriv
    have h1 : HasDerivAt (fun s : ℝ ↦
        -I * Complex.exp (I * (x + (-1) * s)) + Complex.exp (-I * (x + 1 * s))) _ t :=
      ((hE I x (-1) t).const_mul (-I)).add (hE (-I) x 1 t)
    have h2 : HasDerivAt (fun y : ℝ ↦
        I * Complex.exp (I * (-t + 1 * y)) + Complex.exp (-I * (t + 1 * y))) _ x :=
      ((hE I (-t) 1 x).const_mul I).add (hE (-I) t 1 x)
    rw [e1, e2, h1.deriv, h2.deriv]
    simp only [I]
    ring_nf
    simp [Complex.I_sq]
  · rw [(hdx t 0).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) 0 self_mem_Ici),
      (hdt 0 t).deriv]
    simp only [I]
    ring_nf
    simp [Complex.I_sq]
  · rw [(hdt 0 t).deriv, (hdx t 0).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Ici 0) 0 self_mem_Ici)]
    have e1 : I * (((0 : ℝ) : ℂ) + -1 * t) = -I * t := by push_cast; ring
    have e2 : -I * (((0 : ℝ) : ℂ) + 1 * t) = -I * t := by push_cast; ring
    have e3 : I * (-(t : ℂ) + 1 * ((0 : ℝ) : ℂ)) = -I * t := by push_cast; ring
    have e4 : -I * ((t : ℂ) + 1 * ((0 : ℝ) : ℂ)) = -I * t := by push_cast; ring
    rw [e1, e2, e3, e4]
    have hI1 : (1 : ℂ) - I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [I] at this
    have hI2 : I + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [I] at this
    refine ⟨?_, ?_⟩
    · rw [show -I * Complex.exp (-I * t) + Complex.exp (-I * t) =
        (1 - I) * Complex.exp (-I * t) by ring]
      exact mul_ne_zero hI1 (Complex.exp_ne_zero _)
    · rw [show I * Complex.exp (-I * t) + Complex.exp (-I * t) =
        (I + 1) * Complex.exp (-I * t) by ring]
      exact mul_ne_zero hI2 (Complex.exp_ne_zero _)

/-- With the imaginary boundary law `u_x(0, t) = i u_t(0, t)`, `twoWaves` has one energy,
finite or not, at every time. -/
example (s t : ℝ) : halfLineWaveEnergy 1 twoWaves t = halfLineWaveEnergy 1 twoWaves s :=
  halfLineWaveEnergy_eq_of_mem (α := 1) one_pos isOpen_univ ordConnected_univ
    contDiff_twoWaves.contDiffOn (contDiff_twoWaves.contDiffOn.of_le one_le_two)
    (fun x _ t _ ↦ twoWaves_facts.1 x t) (fun t _ ↦ twoWaves_facts.2.1 t) (mem_univ s)
    (mem_univ t)

end MathlibExtTest.Analysis.PDE.WaveImaginaryBoundaryEnergy
