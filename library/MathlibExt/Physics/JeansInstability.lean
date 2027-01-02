/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv


/-!
# Jeans instability of a uniform self-gravitating medium

This module defines the plane-wave phase and the linearized Euler–Poisson system for density,
velocity and potential perturbations of a uniform static barotropic medium, and proves the
Jeans instability theorem for positive `G`, `ρ₀` and `cₛ`, a nonzero wavevector `k` and a nonzero
density amplitude `C`: the dispersion relation with its amplitude formulas, the periodic stable
modes above the Jeans wavenumber `kJ`, an exponentially growing mode for `0 < ‖k‖ < kJ`, and the
Jeans length and mass identities. The proof differentiates the plane waves in space and time,
reduces the system to algebraic amplitude equations, and solves the resulting scalar equations
over the reals and complexes.

Source: MIT OpenCourseWare, *8.902 Astrophysics II*, Fall 2004, lecture notes, Section 1.12,
“Stability: Jeans mass and spiral structure”, Eqs. (1.174)–(1.186), for the perturbation equations,
the scalar dispersion relation and the length and mass convention; the notes do not construct the
vector amplitudes for the converse direction.
https://ocw.mit.edu/courses/8-902-astrophysics-ii-fall-2004/
-/

public section

namespace WantedExt.Physics

open scoped BigOperators

/-- The plane-wave phase `exp (i (k · x - ω t))`, with real spatial coordinates and complex
frequency. -/
@[expose] public noncomputable def jeansPlaneWave (k : EuclideanSpace ℝ (Fin 3)) (ω : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ k x : ℂ) - ω * (t : ℂ)))

/-- The density, velocity and potential plane waves with amplitudes `C`, `V` and `P` satisfy
linearized continuity, momentum and Poisson equations everywhere. Spatial derivatives use the
standard Euclidean coordinate vectors; the velocity is represented by its three complex
components. The background potential is set to zero by the Jeans swindle. -/
@[expose] public noncomputable def JeansPlaneWaveSolves (G ρ₀ cₛ : ℝ)
    (k : EuclideanSpace ℝ (Fin 3)) (ω C : ℂ) (V : Fin 3 → ℂ) (P : ℂ) : Prop :=
  let ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun t x => C * jeansPlaneWave k ω t x
  let v : ℝ → EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ :=
    fun t x j => V j * jeansPlaneWave k ω t x
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun t x => P * jeansPlaneWave k ω t x
  ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
    deriv (fun s => ρ s x) t + (ρ₀ : ℂ) *
        (∑ j : Fin 3, fderiv ℝ (fun y => v t y j) x (EuclideanSpace.single j 1)) = 0 ∧
    (∀ j : Fin 3, deriv (fun s => v s x j) t =
      -((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * fderiv ℝ (ρ t) x (EuclideanSpace.single j 1) -
        fderiv ℝ (Φ t) x (EuclideanSpace.single j 1)) ∧
    Laplacian.laplacian (Φ t) x = ((4 * Real.pi * G : ℝ) : ℂ) * ρ t x

/-- The spatial linear part of the plane-wave phase. -/
private noncomputable def waveLinear (k : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp ((innerSL ℝ) k))

/-- The spatial linear part applied to a point. -/
private theorem waveLinear_apply (k x : EuclideanSpace ℝ (Fin 3)) :
    waveLinear k x = Complex.I * (inner ℝ k x : ℂ) := by
  simp [waveLinear, innerSL_apply_apply]

/-- The Fréchet derivative of a scalar multiple of the plane wave in the spatial variable. -/
private theorem wave_hasFDerivAt (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y => A * jeansPlaneWave k ω t y)
      ((A * jeansPlaneWave k ω t x) • waveLinear k) x := by
  have hφ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) =>
      Complex.I * ((inner ℝ k y : ℂ) - ω * (t : ℂ))) (waveLinear k) x := by
    have hlin : HasFDerivAt (waveLinear k) (waveLinear k) x :=
      (waveLinear k).hasFDerivAt
    have hadd := hlin.add_const (-Complex.I * (ω * (t : ℂ)))
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) =>
        Complex.I * ((inner ℝ k y : ℂ) - ω * (t : ℂ))) =
        fun y => waveLinear k y + (-Complex.I * (ω * (t : ℂ))) := by
      funext y
      simp [waveLinear_apply]
      ring
    rw [hfun]
    exact hadd
  have he := hφ.cexp
  have hm := he.const_mul A
  have hsm : A • ((Complex.exp (Complex.I * ((inner ℝ k x : ℂ) - ω * (t : ℂ)))) •
      waveLinear k) = (A * jeansPlaneWave k ω t x) • waveLinear k := by
    simp only [jeansPlaneWave]
    exact (smul_assoc _ _ _).symm
  simpa only [jeansPlaneWave] using hsm ▸ hm

/-- The Fréchet derivative equation for a scalar multiple of the plane wave. -/
private theorem wave_fderiv (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y => A * jeansPlaneWave k ω t y) x =
      (A * jeansPlaneWave k ω t x) • waveLinear k :=
  (wave_hasFDerivAt k ω A t x).fderiv

/-- The inner product of a vector with a standard basis vector is the coordinate. -/
private theorem inner_single_one (k : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    inner ℝ k (EuclideanSpace.single j 1) = k j := by
  simp [EuclideanSpace.inner_single_right]

/-- The coordinate derivative of a scalar multiple of the plane wave. -/
private theorem wave_coordinate (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    fderiv ℝ (fun y => A * jeansPlaneWave k ω t y) x (EuclideanSpace.single j 1) =
      Complex.I * (k j : ℂ) * A * jeansPlaneWave k ω t x := by
  rw [wave_fderiv, smul_apply, waveLinear_apply, inner_single_one, smul_eq_mul]
  ring

/-- The time derivative of a scalar multiple of the plane wave. -/
private theorem wave_time (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    deriv (fun s => A * jeansPlaneWave k ω s x) t =
      -Complex.I * ω * A * jeansPlaneWave k ω t x := by
  have hof : HasFDerivAt (fun s : ℝ => (s : ℂ)) Complex.ofRealCLM t :=
    Complex.ofRealCLM.hasFDerivAt
  have hmul : HasFDerivAt (fun s : ℝ => ω * (s : ℂ)) (ω • Complex.ofRealCLM) t :=
    hof.const_mul ω
  have hsub : HasFDerivAt (fun s : ℝ => (inner ℝ k x : ℂ) - ω * (s : ℂ))
      (-(ω • Complex.ofRealCLM)) t :=
    hmul.const_sub _
  have hI : HasFDerivAt (fun s : ℝ => Complex.I * ((inner ℝ k x : ℂ) - ω * (s : ℂ)))
      (Complex.I • (-(ω • Complex.ofRealCLM))) t :=
    hsub.const_mul Complex.I
  have hexp := hI.cexp
  have hA := hexp.const_mul A
  have hder := hA.hasDerivAt.deriv
  simp only [jeansPlaneWave] at hder ⊢
  rw [smul_apply, smul_apply, smul_apply, neg_apply, smul_apply,
    Complex.ofRealCLM_apply] at hder
  simp only [smul_eq_mul, Complex.ofReal_one, mul_one] at hder
  rw [hder]
  ring

/-- The second derivative of a scalar multiple of the plane wave on a basis vector pair. -/
private theorem iterated_two_single (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    (iteratedFDeriv ℝ 2 (fun y => A * jeansPlaneWave k ω t y) x)
        ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] =
      A * jeansPlaneWave k ω t x * (Complex.I * (k j : ℂ)) ^ 2 := by
  have h2 : HasFDerivAt (fderiv ℝ (fun y => A * jeansPlaneWave k ω t y))
      (((A * jeansPlaneWave k ω t x) • waveLinear k).smulRight (waveLinear k)) x := by
    have hfun : fderiv ℝ (fun y => A * jeansPlaneWave k ω t y) =
        fun y => (A * jeansPlaneWave k ω t y) • waveLinear k := by
      funext y
      exact wave_fderiv k ω A t y
    rw [hfun]
    exact (wave_hasFDerivAt k ω A t x).smul_const (waveLinear k)
  rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, h2.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, waveLinear_apply,
    inner_single_one, smul_eq_mul]
  ring

/-- The squared norm as a sum of squared complex components. -/
private theorem norm_sq_sum (k : EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin 3, ((k j : ℝ) : ℂ) ^ 2 = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
  have h : (‖k‖ ^ 2 : ℝ) = ∑ j : Fin 3, (k j : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq k]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.norm_eq_abs, sq_abs]
  rw [h]
  norm_cast

/-- The Laplacian of a scalar multiple of the plane wave. -/
private theorem wave_laplacian (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian (fun y => A * jeansPlaneWave k ω t y) x =
      -((‖k‖ ^ 2 : ℝ) : ℂ) * A * jeansPlaneWave k ω t x := by
  have hI2 : ∀ z : ℂ, (Complex.I * z) ^ 2 = -(z ^ 2) := by
    intro z
    rw [mul_pow, pow_two, Complex.I_mul_I]
    ring
  have hsum : ∑ j : Fin 3, (Complex.I * (k j : ℂ)) ^ 2 = -((‖k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hI2, Finset.sum_neg_distrib, norm_sq_sum]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, iterated_two_single, ← Finset.mul_sum]
  rw [hsum]
  ring

/-- The plane wave never vanishes. -/
private theorem wave_ne_zero (k : EuclideanSpace ℝ (Fin 3)) (ω : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : jeansPlaneWave k ω t x ≠ 0 := by
  simp only [jeansPlaneWave]
  exact Complex.exp_ne_zero _

/-- The system holds everywhere exactly when the amplitudes satisfy the algebraic
continuity equation, the three componentwise momentum equations and the algebraic
Poisson equation. -/
private theorem solves_iff (G ρ₀ cₛ : ℝ) (k : EuclideanSpace ℝ (Fin 3))
    (ω C : ℂ) (V : Fin 3 → ℂ) (P : ℂ) :
    JeansPlaneWaveSolves G ρ₀ cₛ k ω C V P ↔
      ω * C = (ρ₀ : ℂ) * ∑ j : Fin 3, (k j : ℂ) * V j ∧
      (∀ j : Fin 3, ω * V j = (((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P) * (k j : ℂ)) ∧
      -((‖k‖ ^ 2 : ℝ) : ℂ) * P = ((4 * Real.pi * G : ℝ) : ℂ) * C := by
  have hunfold : JeansPlaneWaveSolves G ρ₀ cₛ k ω C V P ↔
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        (deriv (fun s => C * jeansPlaneWave k ω s x) t +
            (ρ₀ : ℂ) * (∑ j : Fin 3, fderiv ℝ (fun y => V j * jeansPlaneWave k ω t y) x
              (EuclideanSpace.single j 1)) = 0 ∧
          (∀ j : Fin 3, deriv (fun s => V j * jeansPlaneWave k ω s x) t =
            -((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) *
                fderiv ℝ (fun y => C * jeansPlaneWave k ω t y) x
                  (EuclideanSpace.single j 1) -
              fderiv ℝ (fun y => P * jeansPlaneWave k ω t y) x
                (EuclideanSpace.single j 1)) ∧
          Laplacian.laplacian (fun y => P * jeansPlaneWave k ω t y) x =
            ((4 * Real.pi * G : ℝ) : ℂ) * (C * jeansPlaneWave k ω t x)) := Iff.rfl
  rw [hunfold]
  constructor
  · intro h
    have h0 := h 0 0
    simp only [wave_time, wave_coordinate, wave_laplacian] at h0
    obtain ⟨hcont, hmom, hpois⟩ := h0
    have hw0 : jeansPlaneWave k ω 0 0 ≠ 0 := wave_ne_zero k ω 0 0
    have hsum : (∑ j : Fin 3, Complex.I * (k j : ℂ) * V j * jeansPlaneWave k ω 0 0) =
        Complex.I * jeansPlaneWave k ω 0 0 * ∑ j : Fin 3, (k j : ℂ) * V j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum] at hcont
    refine ⟨?_, ?_, ?_⟩
    · have hfactor : Complex.I * jeansPlaneWave k ω 0 0 *
          (-(ω * C) + (ρ₀ : ℂ) * ∑ j : Fin 3, (k j : ℂ) * V j) = 0 := by
        linear_combination hcont
      have hne : Complex.I * jeansPlaneWave k ω 0 0 ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero hw0
      have hzero : -(ω * C) + (ρ₀ : ℂ) * ∑ j : Fin 3, (k j : ℂ) * V j = 0 :=
        (mul_eq_zero.mp hfactor).resolve_left hne
      linear_combination -hzero
    · intro j
      have hfactor : -Complex.I * jeansPlaneWave k ω 0 0 *
          (ω * V j - ((((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P) * (k j : ℂ))) = 0 := by
        linear_combination hmom j
      have hne : -Complex.I * jeansPlaneWave k ω 0 0 ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw0
      have hzero := (mul_eq_zero.mp hfactor).resolve_left hne
      exact sub_eq_zero.mp hzero
    · have hfactor : (-((‖k‖ ^ 2 : ℝ) : ℂ) * P - ((4 * Real.pi * G : ℝ) : ℂ) * C) *
          jeansPlaneWave k ω 0 0 = 0 := by
        linear_combination hpois
      have hzero := (mul_eq_zero.mp hfactor).resolve_right hw0
      exact sub_eq_zero.mp hzero
  · intro h t x
    obtain ⟨hC, hV, hP⟩ := h
    simp only [wave_time, wave_coordinate, wave_laplacian]
    have hsum : (∑ j : Fin 3, Complex.I * (k j : ℂ) * V j * jeansPlaneWave k ω t x) =
        Complex.I * jeansPlaneWave k ω t x * ∑ j : Fin 3, (k j : ℂ) * V j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-Complex.I * jeansPlaneWave k ω t x) * hC
    · intro j
      linear_combination (-Complex.I * jeansPlaneWave k ω t x) * (hV j)
    · linear_combination (jeansPlaneWave k ω t x) * hP

/-- The squared norm of a nonzero wavevector is nonzero as a complex number. -/
private theorem norm_square_ne (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) :
    ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  have h : (‖k‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
  exact_mod_cast h

/-- For `0 < ρ₀`, `k ≠ 0` and `C ≠ 0`, every solution satisfies the dispersion
relation and has `P = -4πGC/‖k‖²`; when `ω ≠ 0` its velocity is also determined,
as `ωC k/(ρ₀‖k‖²)`. -/
private theorem amplitudes_dispersion (G ρ₀ cₛ : ℝ) (hρ₀ : 0 < ρ₀)
    (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) (ω C : ℂ) (hC : C ≠ 0)
    (V : Fin 3 → ℂ) (P : ℂ) (h : JeansPlaneWaveSolves G ρ₀ cₛ k ω C V P) :
    ω ^ 2 = ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) ∧
    P = -((4 * Real.pi * G : ℝ) : ℂ) * C / ((‖k‖ ^ 2 : ℝ) : ℂ) ∧
    (ω ≠ 0 → ∀ j : Fin 3,
      V j = (ω * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ)) := by
  rw [solves_iff] at h
  obtain ⟨hCont, hV, hP⟩ := h
  have hK : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := norm_square_ne k hk
  have hρ₀' : ρ₀ ≠ 0 := hρ₀.ne'
  have hρ : (ρ₀ : ℂ) ≠ 0 := by exact_mod_cast hρ₀.ne'
  have hP' : P = -((4 * Real.pi * G : ℝ) : ℂ) * C / ((‖k‖ ^ 2 : ℝ) : ℂ) := by
    rw [eq_div_iff_mul_eq hK]
    linear_combination -hP
  have hsumω : (∑ j : Fin 3, (k j : ℂ) * (ω * V j)) =
      ω * ∑ j : Fin 3, (k j : ℂ) * V j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcong : (∑ j : Fin 3, (k j : ℂ) * (ω * V j)) =
      ∑ j : Fin 3, (k j : ℂ) * (((((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P)) * (k j : ℂ)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hV j]
  have hsumS : (∑ j : Fin 3, (k j : ℂ) * (((((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P)) * (k j : ℂ))) =
      ((((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P)) * ((‖k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← norm_sq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hωC : ω ^ 2 * C =
      (ρ₀ : ℂ) * (((((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P)) * ((‖k‖ ^ 2 : ℝ) : ℂ)) := by
    calc ω ^ 2 * C = ω * (ω * C) := by ring
      _ = ω * ((ρ₀ : ℂ) * ∑ j : Fin 3, (k j : ℂ) * V j) := by rw [hCont]
      _ = (ρ₀ : ℂ) * (ω * ∑ j : Fin 3, (k j : ℂ) * V j) := by ring
      _ = (ρ₀ : ℂ) * ∑ j : Fin 3, (k j : ℂ) * (ω * V j) := by rw [← hsumω]
      _ = (ρ₀ : ℂ) * ∑ j : Fin 3, (k j : ℂ) *
          (((((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P)) * (k j : ℂ)) := by rw [hcong]
      _ = (ρ₀ : ℂ) * (((((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P)) * ((‖k‖ ^ 2 : ℝ) : ℂ)) := by
        rw [hsumS]
  have hPK : ((‖k‖ ^ 2 : ℝ) : ℂ) * P = -((4 * Real.pi * G : ℝ) : ℂ) * C := by
    linear_combination -hP
  have hρR : (ρ₀ : ℂ) * (((cₛ ^ 2 / ρ₀ : ℝ)) : ℂ) = ((cₛ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    field_simp
  have hρQ : (ρ₀ : ℂ) * ((4 * Real.pi * G : ℝ) : ℂ) =
      ((4 * Real.pi * G * ρ₀ : ℝ) : ℂ) := by
    rw [show (4 * Real.pi * G * ρ₀ : ℝ) = ρ₀ * (4 * Real.pi * G) by ring]
    exact (Complex.ofReal_mul _ _).symm
  have hcsK : ((cₛ ^ 2 : ℝ) : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) =
      ((cₛ ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofReal_mul _ _).symm
  have hD : ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) =
      ((cₛ ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ) - ((4 * Real.pi * G * ρ₀ : ℝ) : ℂ) :=
    Complex.ofReal_sub _ _
  have hSK : (ρ₀ : ℂ) * (((((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P)) * ((‖k‖ ^ 2 : ℝ) : ℂ)) =
      ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) * C := by
    linear_combination (ρ₀ : ℂ) * hPK + (C * ((‖k‖ ^ 2 : ℝ) : ℂ)) * hρR +
      C * hcsK - C * hρQ - C * hD
  have hω2C : ω ^ 2 * C =
      ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) * C := by
    rw [hωC, hSK]
  have hdisp : ω ^ 2 = ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) :=
    mul_right_cancel₀ hC hω2C
  have hM : ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ) = (ρ₀ : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofReal_mul _ _
  have hρK : ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hK' : (‖k‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    have hreal : ρ₀ * ‖k‖ ^ 2 ≠ 0 := mul_ne_zero hρ₀.ne' hK'
    exact_mod_cast hreal
  have hV' : ω ≠ 0 → ∀ j : Fin 3,
      V j = (ω * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ) := by
    intro hω j
    have hkey : (V j * ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * ω =
        (ω * C * (k j : ℂ)) * ω := by
      linear_combination (((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * (hV j) +
        ((k j : ℂ) * ((((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P))) * hM - (k j : ℂ) * hωC
    have hVM : V j * ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ) = ω * C * (k j : ℂ) :=
      mul_right_cancel₀ hω hkey
    rw [div_mul_eq_mul_div, eq_div_iff_mul_eq hρK]
    exact hVM
  exact ⟨hdisp, hP', hV'⟩

/-- For `0 < ρ₀`, `k ≠ 0` and `C ≠ 0`, velocity and potential amplitudes solving the system exist
exactly when `ω² = cₛ²‖k‖² - 4πGρ₀`. -/
private theorem exists_iff_dispersion (G ρ₀ cₛ : ℝ) (hρ₀ : 0 < ρ₀)
    (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) (ω C : ℂ) (hC : C ≠ 0) :
    (∃ (V : Fin 3 → ℂ) (P : ℂ), JeansPlaneWaveSolves G ρ₀ cₛ k ω C V P) ↔
      ω ^ 2 = ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) := by
  constructor
  · intro h
    obtain ⟨V, P, hS⟩ := h
    exact (amplitudes_dispersion G ρ₀ cₛ hρ₀ k hk ω C hC V P hS).1
  · intro hdisp
    have hK : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := norm_square_ne k hk
    have hρ₀' : ρ₀ ≠ 0 := hρ₀.ne'
    have hK' : (‖k‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    have hρK' : ρ₀ * ‖k‖ ^ 2 ≠ 0 := mul_ne_zero hρ₀.ne' hK'
    have hρ : (ρ₀ : ℂ) ≠ 0 := by exact_mod_cast hρ₀.ne'
    have hM : ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ) = (ρ₀ : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofReal_mul _ _
    have hDM : ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) /
          ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ) =
        (((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) - ((4 * Real.pi * G : ℝ) : ℂ) / ((‖k‖ ^ 2 : ℝ) : ℂ)) := by
      have hreal : (cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀) / (ρ₀ * ‖k‖ ^ 2) =
          (cₛ ^ 2 / ρ₀) - (4 * Real.pi * G) / (‖k‖ ^ 2) := by
        field_simp
      exact_mod_cast hreal
    refine ⟨fun j => (ω * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ),
      -((4 * Real.pi * G : ℝ) : ℂ) * C / ((‖k‖ ^ 2 : ℝ) : ℂ), ?_⟩
    simp only [solves_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hsumV : (∑ j : Fin 3,
            (k j : ℂ) * ((ω * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ))) =
          (ω * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * ((‖k‖ ^ 2 : ℝ) : ℂ) := by
        rw [← norm_sq_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsumV, hM]
      field_simp
    · intro j
      have hcore : ω * (ω * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) =
          (((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C -
            ((4 * Real.pi * G : ℝ) : ℂ) * C / ((‖k‖ ^ 2 : ℝ) : ℂ)) := by
        have e1 : ω * (ω * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) =
            (ω ^ 2 / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * C := by ring
        rw [e1, hdisp, hDM]
        ring
      linear_combination (k j : ℂ) * hcore
    · field_simp

/-- A real-frequency plane wave has unit norm. -/
private theorem wave_real_norm (k : EuclideanSpace ℝ (Fin 3)) (ν t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ‖jeansPlaneWave k (ν : ℂ) t x‖ = 1 := by
  have hphase : Complex.I * ((inner ℝ k x : ℂ) - (ν : ℂ) * (t : ℂ)) =
      Complex.I * (((inner ℝ k x - ν * t : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul]
  simp only [jeansPlaneWave, hphase]
  exact Complex.norm_exp_I_mul_ofReal _

/-- A real-frequency density mode is periodic in time. -/
private theorem wave_periodic (k : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) (hν : ν ≠ 0)
    (C : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun t : ℝ => C * jeansPlaneWave k (ν : ℂ) t x)
      (2 * Real.pi / ν) := by
  intro t
  change C * jeansPlaneWave k (ν : ℂ) (t + 2 * Real.pi / ν) x =
    C * jeansPlaneWave k (ν : ℂ) t x
  suffices h : jeansPlaneWave k (ν : ℂ) (t + 2 * Real.pi / ν) x =
      jeansPlaneWave k (ν : ℂ) t x by rw [h]
  simp only [jeansPlaneWave]
  have hT : ν * (2 * Real.pi / ν) = 2 * Real.pi := by field_simp
  have hTC : (ν : ℂ) * ((2 * Real.pi / ν : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
    exact_mod_cast hT
  have harg : Complex.I * ((inner ℝ k x : ℂ) - (ν : ℂ) * (t : ℂ)) =
      Complex.I * ((inner ℝ k x : ℂ) - (ν : ℂ) * ((t + 2 * Real.pi / ν : ℝ) : ℂ)) +
        2 * (Real.pi : ℂ) * Complex.I := by
    rw [Complex.ofReal_add]
    linear_combination Complex.I * hTC
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The growing-mode phase at time zero is the spatial phase. -/
private theorem wave_zero_phase (k : EuclideanSpace ℝ (Fin 3)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Complex.I * ((inner ℝ k x : ℂ) - (Complex.I * (γ : ℂ)) * ((0 : ℝ) : ℂ)) =
      Complex.I * (inner ℝ k x : ℂ) := by
  rw [Complex.ofReal_zero, mul_zero, sub_zero]

/-- The growing mode factors into its initial value and a real exponential. -/
private theorem wave_growth (k : EuclideanSpace ℝ (Fin 3)) (γ t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    jeansPlaneWave k (Complex.I * (γ : ℂ)) t x =
      jeansPlaneWave k (Complex.I * (γ : ℂ)) 0 x * (Real.exp (γ * t) : ℂ) := by
  have e1 : Complex.I * ((inner ℝ k x : ℂ) - (Complex.I * (γ : ℂ)) * (t : ℂ)) =
      Complex.I * (inner ℝ k x : ℂ) + ((γ * t : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    linear_combination (-((γ : ℂ) * (t : ℂ))) * Complex.I_mul_I
  simp only [jeansPlaneWave, e1, wave_zero_phase, Complex.ofReal_exp, ← Complex.exp_add]

/-- The growing density mode has magnitude scaled by the real exponential. -/
private theorem wave_growth_norm (k : EuclideanSpace ℝ (Fin 3)) (γ t : ℝ)
    (C : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖C * jeansPlaneWave k (Complex.I * (γ : ℂ)) t x‖ = ‖C‖ * Real.exp (γ * t) := by
  have h0 : ‖jeansPlaneWave k (Complex.I * (γ : ℂ)) 0 x‖ = 1 := by
    simp only [jeansPlaneWave, wave_zero_phase]
    exact Complex.norm_exp_I_mul_ofReal _
  have hexp : ‖((Real.exp (γ * t) : ℝ) : ℂ)‖ = |Real.exp (γ * t)| :=
    RCLike.norm_ofReal _
  rw [wave_growth, norm_mul, norm_mul, h0, one_mul, hexp,
    abs_of_nonneg (Real.exp_nonneg _)]

/-- Jeans instability for a uniform static barotropic medium with positive gravitational
constant `G`, background density `ρ₀` and sound speed `cₛ`. For a nonzero real wavevector `k` and
nonzero complex density amplitude `C`, velocity and potential amplitudes solving the linearized
Euler–Poisson system exist exactly when `ω² = cₛ² ‖k‖² - 4πGρ₀`, including `ω = 0`. Every solution
has `P = -4πGC / ‖k‖²`; when `ω ≠ 0`, its velocity is `ωC k / (ρ₀ ‖k‖²)`.

Set `kJ = sqrt (4πGρ₀) / cₛ`. Above `kJ` the two real frequencies give periodic density modes
with constant magnitude. Below `kJ` there is a growing mode with frequency `iγ`, where
`γ = sqrt (4πGρ₀ - cₛ² ‖k‖²) > 0`, and temporal factor `exp (γt)`. Equivalently the wavelength
`2π / ‖k‖` exceeds the Jeans length `lambdaJ = 2π / kJ = sqrt (πcₛ² / (Gρ₀))`. The Jeans mass in the
convention `MJ = (4/3)πρ₀lambdaJ³` equals `(4/3)πρ₀ (πcₛ² / (Gρ₀))^(3/2)`, with real exponent.

The background potential is set to zero (the Jeans swindle), and only the perturbation Poisson
equation is imposed.

Source: MIT OpenCourseWare, *8.902 Astrophysics II*, Fall 2004, lecture notes, Section 1.12,
“Stability: Jeans mass and spiral structure”, Eqs. (1.174)–(1.186), for the perturbation equations,
the scalar dispersion relation and the length and mass convention; the notes do not construct the
vector amplitudes for the converse direction.
https://ocw.mit.edu/courses/8-902-astrophysics-ii-fall-2004/ -/
public theorem jeans_instability (G ρ₀ cₛ : ℝ) (hG : 0 < G) (hρ₀ : 0 < ρ₀)
    (hcₛ : 0 < cₛ) (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) (ω C : ℂ) (hC : C ≠ 0) :
    let kJ : ℝ := Real.sqrt (4 * Real.pi * G * ρ₀) / cₛ
    let lambdaJ : ℝ := 2 * Real.pi / kJ
    let MJ : ℝ := (4 / 3 : ℝ) * Real.pi * ρ₀ * lambdaJ ^ 3
    ((∃ (V : Fin 3 → ℂ) (P : ℂ), JeansPlaneWaveSolves G ρ₀ cₛ k ω C V P) ↔
      ω ^ 2 = ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ)) ∧
    (∀ (V : Fin 3 → ℂ) (P : ℂ), JeansPlaneWaveSolves G ρ₀ cₛ k ω C V P →
      P = -((4 * Real.pi * G : ℝ) : ℂ) * C / ((‖k‖ ^ 2 : ℝ) : ℂ) ∧
      (ω ≠ 0 → ∀ j : Fin 3,
        V j = (ω * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ))) ∧
    (kJ < ‖k‖ →
      let Ω : ℝ := Real.sqrt (cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀)
      0 < Ω ∧
      (∀ ω' : ℂ,
        (∃ (V : Fin 3 → ℂ) (P : ℂ), JeansPlaneWaveSolves G ρ₀ cₛ k ω' C V P) ↔
          ω' = (Ω : ℂ) ∨ ω' = -(Ω : ℂ)) ∧
      (∀ ω' : ℂ, ω' = (Ω : ℂ) ∨ ω' = -(Ω : ℂ) →
        ∀ x : EuclideanSpace ℝ (Fin 3),
          Function.Periodic (fun t : ℝ => C * jeansPlaneWave k ω' t x)
            (2 * Real.pi / Ω) ∧
          ∀ t : ℝ, ‖C * jeansPlaneWave k ω' t x‖ = ‖C‖)) ∧
    (‖k‖ < kJ →
      let γ : ℝ := Real.sqrt (4 * Real.pi * G * ρ₀ - cₛ ^ 2 * ‖k‖ ^ 2)
      0 < γ ∧
      ∃ (V : Fin 3 → ℂ) (P : ℂ),
        JeansPlaneWaveSolves G ρ₀ cₛ k (Complex.I * (γ : ℂ)) C V P ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
          jeansPlaneWave k (Complex.I * (γ : ℂ)) t x =
            jeansPlaneWave k (Complex.I * (γ : ℂ)) 0 x * (Real.exp (γ * t) : ℂ)) ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
          ‖C * jeansPlaneWave k (Complex.I * (γ : ℂ)) t x‖ = ‖C‖ * Real.exp (γ * t))) ∧
    lambdaJ = Real.sqrt (Real.pi * cₛ ^ 2 / (G * ρ₀)) ∧
    (lambdaJ < 2 * Real.pi / ‖k‖ ↔ ‖k‖ < kJ) ∧
    MJ = (4 / 3 : ℝ) * Real.pi * ρ₀ *
      (Real.pi * cₛ ^ 2 / (G * ρ₀)) ^ (3 / 2 : ℝ)
    := by
  intro kJ lambdaJ MJ
  have hknorm : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hX : 0 < 4 * Real.pi * G * ρ₀ := by positivity
  have hkJpos : 0 < kJ := by
    change 0 < Real.sqrt (4 * Real.pi * G * ρ₀) / cₛ
    exact div_pos (Real.sqrt_pos.mpr hX) hcₛ
  have hkJsq : kJ ^ 2 = (4 * Real.pi * G * ρ₀) / (cₛ ^ 2) := by
    change (Real.sqrt (4 * Real.pi * G * ρ₀) / cₛ) ^ 2 = _
    rw [div_pow, Real.sq_sqrt hX.le]
  have hcs2 : 0 < cₛ ^ 2 := by positivity
  have hLJ : lambdaJ = Real.sqrt (Real.pi * cₛ ^ 2 / (G * ρ₀)) := by
    have hcs2' : cₛ ^ 2 ≠ 0 := hcs2.ne'
    have hXne : (4 * Real.pi * G * ρ₀ : ℝ) ≠ 0 := hX.ne'
    have hGρ₀ : G * ρ₀ ≠ 0 := mul_ne_zero hG.ne' hρ₀.ne'
    have hL2 : lambdaJ ^ 2 = Real.pi * cₛ ^ 2 / (G * ρ₀) := by
      change (2 * Real.pi / kJ) ^ 2 = Real.pi * cₛ ^ 2 / (G * ρ₀)
      rw [div_pow, hkJsq]
      field_simp
      norm_num
    have hLnn : 0 ≤ lambdaJ := by
      change 0 ≤ 2 * Real.pi / kJ
      exact div_nonneg (by positivity) hkJpos.le
    rw [← Real.sqrt_sq hLnn, hL2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exists_iff_dispersion G ρ₀ cₛ hρ₀ k hk ω C hC
  · intro V P h
    exact (amplitudes_dispersion G ρ₀ cₛ hρ₀ k hk ω C hC V P h).2
  · intro hlt Ω
    have hY : 0 < cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ := by
      have h1 : kJ ^ 2 < ‖k‖ ^ 2 := by
        have hnn : 0 ≤ ‖k‖ := norm_nonneg _
        have hsum : 0 < ‖k‖ + kJ := add_pos_of_nonneg_of_pos hnn hkJpos
        have hdiff : 0 < ‖k‖ - kJ := sub_pos.mpr hlt
        have hprod := mul_pos hdiff hsum
        rw [show (‖k‖ - kJ) * (‖k‖ + kJ) = ‖k‖ ^ 2 - kJ ^ 2 by ring] at hprod
        exact sub_pos.mp hprod
      rw [hkJsq] at h1
      have h3 := (div_lt_iff₀ hcs2).mp h1
      linarith [h3]
    have hΩ : 0 < Ω := by
      change 0 < Real.sqrt (cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀)
      exact Real.sqrt_pos.mpr hY
    have hΩsq : Ω ^ 2 = cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ := by
      change (Real.sqrt (cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀)) ^ 2 = _
      exact Real.sq_sqrt hY.le
    refine ⟨hΩ, ?_, ?_⟩
    · intro ω'
      have hDΩ : ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) =
          (Ω : ℂ) ^ 2 := by
        exact_mod_cast hΩsq.symm
      rw [exists_iff_dispersion G ρ₀ cₛ hρ₀ k hk ω' C hC, hDΩ]
      exact sq_eq_sq_iff_eq_or_eq_neg
    · intro ω' hω' x
      cases hω' with
      | inl h1 =>
        subst h1
        refine ⟨?_, ?_⟩
        · exact wave_periodic k Ω (ne_of_gt hΩ) C x
        · intro t
          have hn := wave_real_norm k Ω t x
          rw [norm_mul, hn, mul_one]
      | inr h2 =>
        subst h2
        have hcast : (-(Ω : ℂ)) = ((-Ω : ℝ) : ℂ) := by
          rw [Complex.ofReal_neg]
        have hν : -Ω ≠ 0 := neg_ne_zero.mpr (ne_of_gt hΩ)
        refine ⟨?_, ?_⟩
        · have hper := wave_periodic k (-Ω) hν C x
          rw [← hcast] at hper
          have hTeq : 2 * Real.pi / (-Ω) = -(2 * Real.pi / Ω) := by ring
          rw [hTeq] at hper
          have h2 := hper.neg
          rwa [neg_neg] at h2
        · intro t
          rw [hcast]
          have hn := wave_real_norm k (-Ω) t x
          rw [norm_mul, hn, mul_one]
  · intro hlt γ
    have hY : 0 < 4 * Real.pi * G * ρ₀ - cₛ ^ 2 * ‖k‖ ^ 2 := by
      have h1 : ‖k‖ ^ 2 < kJ ^ 2 := by
        have hnn : 0 ≤ ‖k‖ := norm_nonneg _
        have hsum : 0 < ‖k‖ + kJ := add_pos_of_nonneg_of_pos hnn hkJpos
        have hdiff : 0 < kJ - ‖k‖ := sub_pos.mpr hlt
        have hprod := mul_pos hdiff hsum
        rw [show (kJ - ‖k‖) * (‖k‖ + kJ) = kJ ^ 2 - ‖k‖ ^ 2 by ring] at hprod
        exact sub_pos.mp hprod
      rw [hkJsq] at h1
      have h3 := (lt_div_iff₀ hcs2).mp h1
      linarith [h3]
    have hγ : 0 < γ := by
      change 0 < Real.sqrt (4 * Real.pi * G * ρ₀ - cₛ ^ 2 * ‖k‖ ^ 2)
      exact Real.sqrt_pos.mpr hY
    have hγsq : γ ^ 2 = 4 * Real.pi * G * ρ₀ - cₛ ^ 2 * ‖k‖ ^ 2 := by
      change (Real.sqrt (4 * Real.pi * G * ρ₀ - cₛ ^ 2 * ‖k‖ ^ 2)) ^ 2 = _
      exact Real.sq_sqrt hY.le
    refine ⟨hγ, ?_⟩
    have hdisp : (Complex.I * (γ : ℂ)) ^ 2 =
        ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) := by
      have e1 : (Complex.I * (γ : ℂ)) ^ 2 = -(((γ ^ 2 : ℝ)) : ℂ) := by
        rw [mul_pow, pow_two, Complex.I_mul_I, ← Complex.ofReal_pow]
        ring
      rw [e1, hγsq]
      have hneg : (4 * Real.pi * G * ρ₀ - cₛ ^ 2 * ‖k‖ ^ 2 : ℝ) =
          -(cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀) := by ring
      rw [hneg, Complex.ofReal_neg, neg_neg]
    obtain ⟨V, P, hsol⟩ := (exists_iff_dispersion G ρ₀ cₛ hρ₀ k hk _ C hC).mpr hdisp
    refine ⟨V, P, hsol, ?_, ?_⟩
    · intro t x
      exact wave_growth k γ t x
    · intro t x
      exact wave_growth_norm k γ t C x
  · exact hLJ
  · change (2 * Real.pi / kJ) < 2 * Real.pi / ‖k‖ ↔ ‖k‖ < kJ
    exact div_lt_div_iff_of_pos_left Real.two_pi_pos hkJpos hknorm
  · have hXnn : 0 ≤ Real.pi * cₛ ^ 2 / (G * ρ₀) := by positivity
    have h3 : lambdaJ ^ 3 = (Real.pi * cₛ ^ 2 / (G * ρ₀)) ^ (3 / 2 : ℝ) := by
      rw [hLJ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hXnn]
      congr 1
      norm_num
    change (4 / 3 : ℝ) * Real.pi * ρ₀ * lambdaJ ^ 3 =
      (4 / 3 : ℝ) * Real.pi * ρ₀ * (Real.pi * cₛ ^ 2 / (G * ρ₀)) ^ (3 / 2 : ℝ)
    rw [h3]

end WantedExt.Physics
