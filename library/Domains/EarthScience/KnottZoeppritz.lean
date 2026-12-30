/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Knott–Zoeppritz equations for a welded interface

For P incidence, remove the common phase from the displacements and the common phase times
`iω` from the tractions. The same four boundary values give the matrix equation, the real
flux pairing and the two independent impedance equations at normal incidence.

The plane-wave independence result concerns distinct frequency pairs. The fields in the
boundary problem already have a common frequency and horizontal slowness.
-/

namespace WantedExt.EarthScience.SeismicWavesSourcesFreeOscillationsWanted

noncomputable section

/-! ## Wave fields and boundary conditions -/

/-- The two media in the Knott–Zoeppritz problem: P and S speeds `αⱼ, βⱼ` and density `ρⱼ`
with `0 < βⱼ < αⱼ` and `0 < ρⱼ` for each `j = 1, 2`. The first medium occupies `z < 0`.
Here and in the wave formulas, division by zero and `Real.sqrt` of a negative number give
zero, and `‖·‖` on `ℂ` denotes the complex modulus. -/
public structure Bimaterial where
  α₁ : ℝ
  β₁ : ℝ
  ρ₁ : ℝ
  α₂ : ℝ
  β₂ : ℝ
  ρ₂ : ℝ
  pos : 0 < β₁ ∧ β₁ < α₁ ∧ 0 < ρ₁ ∧ 0 < β₂ ∧ β₂ < α₂ ∧ 0 < ρ₂

/-- Vertical slowness at speed `v` in the Knott–Zoeppritz problem: for `d = 1/v² - p²`,
use `√d` if `d ≥ 0`, and `i√(-d)` otherwise. Division by zero and real square roots of
negative arguments give zero; `‖·‖` on `ℂ` is the modulus. -/
@[expose] public def vslow (v p : ℝ) : ℂ :=
  if p ^ 2 ≤ 1 / v ^ 2 then (Real.sqrt (1 / v ^ 2 - p ^ 2) : ℂ)
  else Complex.I * (Real.sqrt (p ^ 2 - 1 / v ^ 2) : ℂ)

/-- The Knott–Zoeppritz phase `exp(iω(px + qz - t))` for complex vertical slowness `q`.
`‖·‖` on `ℂ` is the modulus; division by zero and real square roots of negatives give zero
in the slowness convention. -/
@[expose] public def phase (ω p : ℝ) (q : ℂ) (x z t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ω * ((p * x : ℝ) + q * z - t))

/-- Upper displacement in the Knott–Zoeppritz problem. With `ξ, η` the P and S vertical
slownesses of medium 1 and `E(q) = exp(iω(px + qz - t))`, this is
`α₁(p,ξ)E(ξ) + α₁(p,-ξ)r₀E(-ξ) + β₁(-η,-p)r₁E(-η)`. Division by zero and real square roots
of negatives give zero; `‖·‖` on `ℂ` is the modulus. -/
@[expose] public def upperField (M : Bimaterial) (ω p : ℝ) (r : Fin 4 → ℂ)
    (x z t : ℝ) : Fin 2 → ℂ :=
  let ξ := vslow M.α₁ p
  let η := vslow M.β₁ p
  ![M.α₁ * p * phase ω p ξ x z t + M.α₁ * p * r 0 * phase ω p (-ξ) x z t +
      M.β₁ * (-η) * r 1 * phase ω p (-η) x z t,
    M.α₁ * ξ * phase ω p ξ x z t + M.α₁ * (-ξ) * r 0 * phase ω p (-ξ) x z t +
      M.β₁ * (-p) * r 1 * phase ω p (-η) x z t]

/-- Lower displacement in the Knott–Zoeppritz problem. With `ξ, η` the P and S vertical
slownesses of medium 2 and `E(q) = exp(iω(px + qz - t))`, this is
`α₂(p,ξ)r₂E(ξ) + β₂(η,-p)r₃E(η)`. Division by zero and real square roots of negatives give
zero; `‖·‖` on `ℂ` is the modulus. -/
@[expose] public def lowerField (M : Bimaterial) (ω p : ℝ) (r : Fin 4 → ℂ)
    (x z t : ℝ) : Fin 2 → ℂ :=
  let ξ := vslow M.α₂ p
  let η := vslow M.β₂ p
  ![M.α₂ * p * r 2 * phase ω p ξ x z t + M.β₂ * η * r 3 * phase ω p η x z t,
    M.α₂ * ξ * r 2 * phase ω p ξ x z t + M.β₂ * (-p) * r 3 * phase ω p η x z t]

/-- Traction at `z = 0` in the Knott–Zoeppritz problem:
`(μ(∂z uₓ + ∂x u_z), λ(∂x uₓ + ∂z u_z) + 2μ ∂z u_z)` with `μ = ρβ²`, `λ = ρ(α² - 2β²)`.
A missing derivative, division by zero and real square roots of negatives give zero;
`‖·‖` on `ℂ` is the modulus. -/
@[expose] public def interfaceTraction (α β ρ : ℝ) (u : ℝ → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    Fin 2 → ℂ :=
  let dx := fun i => deriv (fun x' => u x' 0 t i) x
  let dz := fun i => deriv (fun z => u x z t i) 0
  ![(ρ * β ^ 2 : ℝ) * (dz 0 + dx 1),
    (ρ * (α ^ 2 - 2 * β ^ 2) : ℝ) * (dx 0 + dz 1) + (2 * ρ * β ^ 2 : ℝ) * dz 1]

/-- Knott–Zoeppritz welded contact: at `z = 0`, for every `x, t`, both `u₁ = u₂` and
`(σₓz, σzz)₁ = (σₓz, σzz)₂` for `upperField` and `lowerField` with amplitudes
`r = (R_PP, R_PS, T_PP, T_PS)`. A missing derivative, division by zero and real square roots
of negatives give zero; `‖·‖` on `ℂ` is the modulus. -/
@[expose] public def WeldedContact (M : Bimaterial) (ω p : ℝ) (r : Fin 4 → ℂ) : Prop :=
  ∀ x t : ℝ, upperField M ω p r x 0 t = lowerField M ω p r x 0 t ∧
    interfaceTraction M.α₁ M.β₁ M.ρ₁ (upperField M ω p r) x t =
      interfaceTraction M.α₂ M.β₂ M.ρ₂ (lowerField M ω p r) x t

/-- Knott–Zoeppritz flux indicator: `1` if `p < 1/v`, `0` otherwise. For `v > 0` and `p ≥ 0`
this selects positive real vertical slowness, excluding grazing incidence. Division by zero
and real square roots of negatives give zero; `‖·‖` on `ℂ` is the modulus. -/
@[expose] public def propagates (v p : ℝ) : ℝ := if p < 1 / v then 1 else 0

/-! ## Distinct phases as characters of the interface -/

private def waveChar (k : ℝ × ℝ) : Multiplicative (ℝ × ℝ) →* ℂ where
  toFun y := Complex.exp (Complex.I * (k.1 * y.toAdd.1 - k.2 * y.toAdd.2))
  map_one' := by simp
  map_mul' x y := by
    rw [← Complex.exp_add]
    rw [show (x * y).toAdd = x.toAdd + y.toAdd by rfl, Prod.fst_add, Prod.snd_add]
    push_cast
    congr 1
    ring

private lemma freq_eq (a b : ℝ) (h : ∀ x : ℝ,
    Complex.exp (Complex.I * (a * x : ℝ)) = Complex.exp (Complex.I * (b * x : ℝ))) : a = b := by
  have hd (k : ℝ) : deriv (fun x : ℝ => Complex.exp (Complex.I * (k * x : ℝ))) 0 =
      Complex.I * k := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul k).ofReal_comp.const_mul
      Complex.I).cexp.deriv)
  have e := (hd a).symm.trans ((congrArg (fun f : ℝ → ℂ => deriv f 0) (funext h)).trans (hd b))
  exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero e)

private lemma waveChar_injective : Function.Injective waveChar := by
  intro a b h
  apply Prod.ext
  · apply freq_eq
    intro x
    simpa [waveChar] using DFunLike.congr_fun h (Multiplicative.ofAdd (x, 0))
  · apply freq_eq
    intro t
    simpa [waveChar] using DFunLike.congr_fun h (Multiplicative.ofAdd (0, -t))

private lemma independent_waves (N : ℕ) (A : Fin N → ℂ) (kω : Fin N → ℝ × ℝ)
    (hk : Function.Injective kω)
    (h : ∀ x t : ℝ, ∑ j, A j * Complex.exp (Complex.I * ((kω j).1 * x - (kω j).2 * t)) = 0) :
    ∀ j, A j = 0 := by
  apply Fintype.linearIndependent_iff.mp
    ((linearIndependent_monoidHom _ ℂ).comp _ (waveChar_injective.comp hk)) A
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact h y.toAdd.1 y.toAdd.2

/-! ## Removing the common phase -/

private lemma dispersion {v : ℝ} (hv : 0 < v) (p : ℝ) :
    (v : ℂ) ^ 2 * (p ^ 2 + vslow v p ^ 2) = 1 := by
  have h : vslow v p ^ 2 = ((1 / v ^ 2 - p ^ 2 : ℝ) : ℂ) := by
    unfold vslow
    split
    · next h => rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith only [h])]
    · next h =>
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
          Real.sq_sqrt (by linarith only [h]), neg_one_mul,
          ← Complex.ofReal_neg, neg_sub]
  rw [h]
  push_cast
  rw [add_sub_cancel, mul_one_div, div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hv.ne'))]

private lemma phase_zero (ω p x t : ℝ) (q : ℂ) : phase ω p q x 0 t = phase ω p 0 x 0 t := by
  simp [phase]

private lemma dx_phase (ω p x t : ℝ) (c : ℂ) :
    deriv (fun y => c * phase ω p 0 y 0 t) x =
      c * p * (Complex.I * ω * phase ω p 0 x 0 t) := by
  have dx := ((hasDerivAt_id' x).const_mul p).ofReal_comp
  have ds := (dx.add_const (0 * ((0 : ℝ) : ℂ))).fun_sub (hasDerivAt_const x (t : ℂ))
  unfold phase
  rw [((ds.const_mul (Complex.I * ω)).cexp.const_mul c).deriv]
  push_cast
  ring

private lemma dz_phase (ω p x t : ℝ) (q c : ℂ) :
    HasDerivAt (fun z => c * phase ω p q x z t)
      (c * q * (Complex.I * ω * phase ω p 0 x 0 t)) 0 := by
  have dz := (hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul q
  have ds := (dz.const_add ((p * x : ℝ) : ℂ)).fun_sub (hasDerivAt_const (0 : ℝ) (t : ℂ))
  unfold phase
  convert (ds.const_mul (Complex.I * ω)).cexp.const_mul c using 1
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero]
  ring

-- P and S are the sums of the speed-scaled amplitudes of each mode, Q and T the sums
-- weighted also by signed vertical slowness. The last two entries omit the factor iω.
private def boundary (ρ β p : ℝ) (P Q S T : ℂ) : Fin 4 → ℂ :=
  let X := p * P + T
  let Z := Q - p * S
  ![X, Z, ρ * S + (2 * ρ * β ^ 2 * p : ℝ) * Z, ρ * P - (2 * ρ * β ^ 2 * p : ℝ) * X]

private def Matches (u : ℝ → ℝ → ℝ → Fin 2 → ℂ) (α β ρ ω p : ℝ) (d : Fin 4 → ℂ) : Prop :=
  ∀ x t : ℝ, let E := phase ω p 0 x 0 t
    let D := Complex.I * ω * E
    u x 0 t = ![d 0 * E, d 1 * E] ∧
      interfaceTraction α β ρ u x t = ![d 2 * D, d 3 * D]

private lemma matches_of_deriv {u : ℝ → ℝ → ℝ → Fin 2 → ℂ} {α β ρ ω p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (P Q S T : ℂ)
    (hu : ∀ x t, u x 0 t = ![(p * P + T) * phase ω p 0 x 0 t, (Q - p * S) * phase ω p 0 x 0 t])
    (hx : ∀ x t, deriv (fun z => u x z t 0) 0 =
      (p * Q + vslow β p ^ 2 * S) * (Complex.I * ω * phase ω p 0 x 0 t))
    (hz : ∀ x t, deriv (fun z => u x z t 1) 0 =
      (vslow α p ^ 2 * P - p * T) * (Complex.I * ω * phase ω p 0 x 0 t)) :
    Matches u α β ρ ω p (boundary ρ β p P Q S T) := by
  intro x t
  refine ⟨hu x t, ?_⟩
  simp only [interfaceTraction, hx, hz, hu, Matrix.cons_val_zero, Matrix.cons_val_one, dx_phase]
  generalize Complex.I * ω * phase ω p 0 x 0 t = D
  simp [boundary, Matrix.vecCons_inj]
  constructor
  · linear_combination (ρ : ℂ) * S * D * dispersion hβ p
  · linear_combination (ρ : ℂ) * P * D * dispersion hα p

private def upperData (M : Bimaterial) (p : ℝ) (r : Fin 4 → ℂ) : Fin 4 → ℂ :=
  boundary M.ρ₁ M.β₁ p (M.α₁ * (1 + r 0)) (vslow M.α₁ p * (M.α₁ * (1 - r 0)))
    (M.β₁ * r 1) (-vslow M.β₁ p * (M.β₁ * r 1))

private def lowerData (M : Bimaterial) (p : ℝ) (r : Fin 4 → ℂ) : Fin 4 → ℂ :=
  boundary M.ρ₂ M.β₂ p (M.α₂ * r 2) (vslow M.α₂ p * (M.α₂ * r 2))
    (M.β₂ * r 3) (vslow M.β₂ p * (M.β₂ * r 3))

private lemma upper_matches (M : Bimaterial) (ω p : ℝ) (r : Fin 4 → ℂ) :
    Matches (upperField M ω p r) M.α₁ M.β₁ M.ρ₁ ω p (upperData M p r) := by
  apply matches_of_deriv (M.pos.1.trans M.pos.2.1) M.pos.1
  · intro x t
    simp [upperField, phase_zero, Matrix.vecCons_inj]
    constructor <;> ring
  all_goals
    intro x t
    simp only [upperField, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [(((dz_phase ω p x t _ _).fun_add (dz_phase ω p x t _ _)).fun_add
      (dz_phase ω p x t _ _)).deriv]
    ring

private lemma lower_matches (M : Bimaterial) (ω p : ℝ) (r : Fin 4 → ℂ) :
    Matches (lowerField M ω p r) M.α₂ M.β₂ M.ρ₂ ω p (lowerData M p r) := by
  obtain ⟨_, _, _, hβ, hβα, _⟩ := M.pos
  apply matches_of_deriv (hβ.trans hβα) hβ
  · intro x t
    simp [lowerField, phase_zero, Matrix.vecCons_inj]
    constructor <;> ring
  all_goals
    intro x t
    simp only [lowerField, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [((dz_phase ω p x t _ _).fun_add (dz_phase ω p x t _ _)).deriv]
    ring

private lemma welded_iff (M : Bimaterial) {ω : ℝ} (hω : 0 < ω) (p : ℝ) (r : Fin 4 → ℂ) :
    WeldedContact M ω p r ↔ upperData M p r = lowerData M p r := by
  constructor
  · intro h
    have h0 := h 0 0
    obtain ⟨hu, ht⟩ := upper_matches M ω p r 0 0
    obtain ⟨hl, hs⟩ := lower_matches M ω p r 0 0
    rw [hu, hl, ht, hs] at h0
    have hn := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne')
    have hz : phase ω p 0 0 0 0 = 1 := by simp [phase]
    simp only [hz, mul_one, Matrix.vecCons_inj, mul_left_inj' hn, and_true] at h0
    funext i
    fin_cases i
    · exact h0.1.1
    · exact h0.1.2
    · exact h0.2.1
    · exact h0.2.2
  · intro h x t
    obtain ⟨hu, ht⟩ := upper_matches M ω p r x t
    obtain ⟨hl, hs⟩ := lower_matches M ω p r x t
    rw [hu, hl, ht, hs, h]
    exact ⟨rfl, rfl⟩

/-! ## The four columns of the system -/

-- Take the traces of the two reflected waves with a minus sign, then those of the two
-- transmitted waves. The right side is the incident trace, i.e. the upper trace at r = 0.
private def systemMatrix (M : Bimaterial) (p : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i => ![
    -boundary M.ρ₁ M.β₁ p M.α₁ (-vslow M.α₁ p * M.α₁) 0 0 i,
    -boundary M.ρ₁ M.β₁ p 0 0 M.β₁ (-vslow M.β₁ p * M.β₁) i,
    boundary M.ρ₂ M.β₂ p M.α₂ (vslow M.α₂ p * M.α₂) 0 0 i,
    boundary M.ρ₂ M.β₂ p 0 0 M.β₂ (vslow M.β₂ p * M.β₂) i]

private lemma matrix_eq (M : Bimaterial) (p : ℝ) (r : Fin 4 → ℂ) :
    (systemMatrix M p).mulVec r = upperData M p 0 + lowerData M p r - upperData M p r := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, systemMatrix, upperData,
    lowerData, boundary] <;> ring

private lemma welded_system (M : Bimaterial) (p : ℝ) {ω : ℝ} (hω : 0 < ω) (r : Fin 4 → ℂ) :
    WeldedContact M ω p r ↔ (systemMatrix M p).mulVec r = upperData M p 0 := by
  rw [welded_iff M hω, matrix_eq, eq_comm (a := _ - _), eq_sub_iff_add_eq, add_right_inj]

private lemma unique_welded (M : Bimaterial) (p : ℝ) (h : (systemMatrix M p).det ≠ 0)
    (ω : ℝ) (hω : 0 < ω) : ∃! r, WeldedContact M ω p r := by
  have hu := (systemMatrix M p).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)
  obtain ⟨r, hr⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (upperData M p 0)
  exact ⟨r, (welded_system M p hω r).mpr hr, fun s hs =>
    Matrix.mulVec_injective_iff_isUnit.mpr hu (((welded_system M p hω s).mp hs).trans hr.symm)⟩

/-! ## Real vertical flux -/

open scoped ComplexConjugate

private def flux (d : Fin 4 → ℂ) : ℝ := (d 0 * conj (d 2) + d 1 * conj (d 3)).re

-- The terms with 2μp are skew in the two displacement components. The remaining
-- cross terms between P and S also have zero real part, even for complex slownesses.
private lemma flux_boundary (ρ β p : ℝ) (P Q S T : ℂ) :
    flux (boundary ρ β p P Q S T) = ρ * ((Q * conj P).re + (T * conj S).re) := by
  simp [flux, boundary, Complex.mul_re, Complex.mul_im, sq]
  ring

private lemma flux_upper (M : Bimaterial) (p : ℝ) (r : Fin 4 → ℂ) (q : ℝ)
    (hq : vslow M.α₁ p = q) :
    flux (upperData M p r) = M.ρ₁ * M.α₁ ^ 2 * q * (1 - ‖r 0‖ ^ 2) -
      M.ρ₁ * M.β₁ ^ 2 * (vslow M.β₁ p).re * ‖r 1‖ ^ 2 := by
  rw [upperData, flux_boundary, hq]
  simp [Complex.mul_re, Complex.mul_im, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma flux_lower (M : Bimaterial) (p : ℝ) (r : Fin 4 → ℂ) :
    flux (lowerData M p r) = M.ρ₂ * M.α₂ ^ 2 * (vslow M.α₂ p).re * ‖r 2‖ ^ 2 +
      M.ρ₂ * M.β₂ ^ 2 * (vslow M.β₂ p).re * ‖r 3‖ ^ 2 := by
  rw [lowerData, flux_boundary]
  simp [Complex.mul_re, Complex.mul_im, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma subcritical {v p : ℝ} (hv : 0 < v) (hp : 0 ≤ p) :
    p ^ 2 < 1 / v ^ 2 ↔ p < 1 / v := by
  simpa only [div_pow, one_pow] using sq_lt_sq₀ hp (one_div_pos.mpr hv).le

private lemma re_vslow {v p : ℝ} (hv : 0 < v) (hp : 0 ≤ p) :
    (vslow v p).re = Real.sqrt (1 / v ^ 2 - p ^ 2) * propagates v p := by
  unfold vslow propagates
  simp only [← subcritical hv hp]
  rcases lt_trichotomy (p ^ 2) (1 / v ^ 2) with h | h | h
  · rw [ite_eq_left h.le, ite_eq_left h, mul_one, Complex.ofReal_re]
  · simp [h]
  · rw [ite_eq_right h.not_ge, ite_eq_right h.not_gt]
    simp

/-! ## Normal incidence -/

private lemma normal_slowness {v : ℝ} (hv : 0 < v) : vslow v 0 = (v : ℂ)⁻¹ := by
  simp [vslow, sq_nonneg, Real.sqrt_sq hv.le]

private lemma normal_contact (M : Bimaterial) (r : Fin 4 → ℂ)
    (h : upperData M 0 r = lowerData M 0 r) :
    -r 1 = r 3 ∧ 1 - r 0 = r 2 ∧
    (M.ρ₁ * M.β₁ : ℝ) * r 1 = (M.ρ₂ * M.β₂ : ℝ) * r 3 ∧
    (M.ρ₁ * M.α₁ : ℝ) * (1 + r 0) = (M.ρ₂ * M.α₂ : ℝ) * r 2 := by
  obtain ⟨hb, hba, _, hd, hdc, _⟩ := M.pos
  have ha := hb.trans hba
  have hc := hd.trans hdc
  simpa [upperData, lowerData, boundary, Matrix.vecCons_inj, normal_slowness ha,
    normal_slowness hb, normal_slowness hc, normal_slowness hd, mul_assoc,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ha.ne'),
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hb.ne'),
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc.ne'),
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hd.ne')] using h

private lemma normal_p {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {R T : ℂ}
    (hu : 1 - R = T) (ht : a * (1 + R) = b * T) :
    R = ((b - a) / (b + a) : ℝ) ∧ T = (2 * a / (a + b) : ℝ) ∧
      ((b - a) / (b + a)) ^ 2 + b / a * (2 * a / (a + b)) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (add_pos hb ha).ne')]
    push_cast
    linear_combination ht - (b : ℂ) * hu
  · rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (add_pos ha hb).ne')]
    push_cast
    linear_combination -ht - (a : ℂ) * hu
  · rw [add_comm b a]
    field_simp
    ring


/-! ## Reflection, transmission and flux partition -/

/-- **Knott–Zoeppritz reflection, transmission and energy-flux partition.**
A welded bimaterial consists of two isotropic half-spaces, medium 1 in $z < 0$ and medium 2 in $z >
0$, with P speeds $\alpha_j$, S speeds $\beta_j$ and densities $\rho_j$, where $0 < \beta_j <
\alpha_j$ and $\rho_j > 0$; in medium $j$, $\mu = \rho_j \beta_j^2$ and $\lambda =
\rho_j(\alpha_j^2 - 2\beta_j^2)$. For a horizontal slowness $p$ and a speed $v$, the vertical
slowness is $\sqrt{v^{-2} - p^2}$ when $p^2 \le v^{-2}$ and $i\sqrt{p^2 - v^{-2}}$ otherwise; write
$\xi_j$ and $\eta_j$ for it with $v = \alpha_j$ and $v = \beta_j$. For a frequency $\omega$ and a
coefficient vector $r = (R_{PP}, R_{PS}, T_{PP}, T_{PS}) \in \mathbb{C}^4$, with $E(q) =
\exp(i\omega(px + qz - t))$, the displacement $(u_x, u_z)$ is $\alpha_1 (p, \xi_1) E(\xi_1) +
\alpha_1 (p, -\xi_1) R_{PP} E(-\xi_1) + \beta_1 (-\eta_1, -p) R_{PS} E(-\eta_1)$ in medium 1
(incident P, reflected P and reflected SV waves) and $\alpha_2 (p, \xi_2) T_{PP} E(\xi_2) + \beta_2
(\eta_2, -p) T_{PS} E(\eta_2)$ in medium 2 (transmitted P and SV waves). Welded contact holds for
$(\omega, p, r)$ when $u_x$, $u_z$ and the tractions $\sigma_{xz} = \mu(\partial_z u_x + \partial_x
u_z)$ and $\sigma_{zz} = \lambda(\partial_x u_x + \partial_z u_z) + 2\mu \partial_z u_z$ of the two
media agree at $z = 0$ for all $x$ and $t$. The propagation indicator $\chi_v(p)$ is $1$ if $p <
1/v$ and $0$ otherwise.
1. Plane waves $A_k e^{i(k_k x - \omega_k t)}$ with distinct real pairs $(k_k, \omega_k)$ and
   complex $A_k$, finitely many, summing to zero for all $x, t$ all vanish (so interface
   conditions force one horizontal slowness and frequency: generalized Snell's law);
2. there are a $4 \times 4$ complex matrix $Z(p)$ and a vector $b(p)$ such that for
   $0 \le p < 1/\alpha_1$ and every $\omega > 0$, welded contact is the linear system
   $Z(p) r = b(p)$, independent of $\omega$, and it has exactly one solution $r$ when
   $\det Z(p) \ne 0$;
3. for $\omega > 0$, $0 \le p < 1/\alpha_1$ and welded $r$, with the real numbers
   $\xi_j = \sqrt{\alpha_j^{-2} - p^2}$ and $\eta_j = \sqrt{\beta_j^{-2} - p^2}$ (used only when the
   indicator is $1$) and $E_1 = \rho_1 \alpha_1^2 \xi_1$, the weighted squared coefficients of the
   propagating waves sum to $1$:
   $|R_{PP}|^2 + \frac{\rho_1 \beta_1^2 \eta_1}{E_1} |R_{PS}|^2 \chi_{\beta_1}(p) +
   \frac{\rho_2 \alpha_2^2 \xi_2}{E_1} |T_{PP}|^2 \chi_{\alpha_2}(p) +
   \frac{\rho_2 \beta_2^2 \eta_2}{E_1} |T_{PS}|^2 \chi_{\beta_2}(p) = 1$;
4. at $p = 0$, for $\omega > 0$ and welded $r$, with impedances $Z_j = \rho_j \alpha_j$:
   $R_{PS} = T_{PS} = 0$, $R_{PP} = (Z_2 - Z_1)/(Z_2 + Z_1)$, $T_{PP} = 2Z_1/(Z_1 + Z_2)$ and
   $R_{PP}^2 + (Z_2/Z_1) T_{PP}^2 = 1$.

Sources:
- C. G. Knott, Reflexion and refraction of elastic waves, with seismological applications,
  *Philosophical Magazine* (5) 48 (1899), pp. 64–97,
  [DOI:10.1080/14786449908621305](https://doi.org/10.1080/14786449908621305), credited for items 1
  to 3, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University
  Science Books (2002), §5.2.1, p. 128, §5.2.4, pp. 139–145, and §5.2.5, pp. 145–147
  (not read; unverified).
- K. Zoeppritz, Erdbebenwellen VII. VIIb. Über Reflexion und Durchgang seismischer Wellen durch
  Unstetigkeitsflächen, *Nachrichten von der Königlichen Gesellschaft der Wissenschaften zu
  Göttingen, Mathematisch-Physikalische Klasse* (1919), pp. 66–84, credited for items 1 and 2, as
  presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science
  Books (2002), §5.2.1, p. 128, and §5.2.4, pp. 139–145 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §5.2.1, p. 128, and §5.2.4, pp. 139–145, for items 1, 2 and 4, and §5.2.5, pp. 145–147, for
  item 3 (not read; unverified). -/
public theorem knott_zoeppritz_reflection_transmission (M : Bimaterial) :
    (∀ (N : ℕ) (A : Fin N → ℂ) (kω : Fin N → ℝ × ℝ), Function.Injective kω →
      (∀ x t : ℝ, ∑ j, A j * Complex.exp (Complex.I * ((kω j).1 * x - (kω j).2 * t)) = 0) →
      ∀ j, A j = 0) ∧
    (∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (b : ℝ → Fin 4 → ℂ),
      ∀ p : ℝ, 0 ≤ p → p < 1 / M.α₁ →
        (∀ ω : ℝ, 0 < ω → ∀ r, WeldedContact M ω p r ↔ Matrix.mulVec (Z p) r = b p) ∧
        ((Z p).det ≠ 0 → ∀ ω : ℝ, 0 < ω → ∃! r, WeldedContact M ω p r)) ∧
    (∀ (ω p : ℝ) (r : Fin 4 → ℂ), 0 < ω → 0 ≤ p → p < 1 / M.α₁ → WeldedContact M ω p r →
      let ξ₁ := Real.sqrt (1 / M.α₁ ^ 2 - p ^ 2)
      let η₁ := Real.sqrt (1 / M.β₁ ^ 2 - p ^ 2)
      let ξ₂ := Real.sqrt (1 / M.α₂ ^ 2 - p ^ 2)
      let η₂ := Real.sqrt (1 / M.β₂ ^ 2 - p ^ 2)
      let E := M.ρ₁ * M.α₁ ^ 2 * ξ₁
      ‖r 0‖ ^ 2 + M.ρ₁ * M.β₁ ^ 2 * η₁ / E * ‖r 1‖ ^ 2 * propagates M.β₁ p +
        M.ρ₂ * M.α₂ ^ 2 * ξ₂ / E * ‖r 2‖ ^ 2 * propagates M.α₂ p +
        M.ρ₂ * M.β₂ ^ 2 * η₂ / E * ‖r 3‖ ^ 2 * propagates M.β₂ p = 1) ∧
    (∀ (ω : ℝ) (r : Fin 4 → ℂ), 0 < ω → WeldedContact M ω 0 r →
      let Z₁ := M.ρ₁ * M.α₁
      let Z₂ := M.ρ₂ * M.α₂
      r 1 = 0 ∧ r 3 = 0 ∧ r 0 = ((Z₂ - Z₁) / (Z₂ + Z₁) : ℝ) ∧ r 2 = (2 * Z₁ / (Z₁ + Z₂) : ℝ) ∧
      ((Z₂ - Z₁) / (Z₂ + Z₁)) ^ 2 + Z₂ / Z₁ * (2 * Z₁ / (Z₁ + Z₂)) ^ 2 = 1) := by
  obtain ⟨hb, hba, hρ, hd, hdc, hσ⟩ := M.pos
  have ha := hb.trans hba
  have hc := hd.trans hdc
  refine ⟨independent_waves, ⟨systemMatrix M, fun p => upperData M p 0,
    fun p _ _ => ⟨fun _ hω => welded_system M p hω, unique_welded M p⟩⟩, ?_, ?_⟩
  · intro ω p r hω hp hi hw
    have hs := (subcritical ha hp).mpr hi
    have hq : vslow M.α₁ p = (Real.sqrt (1 / M.α₁ ^ 2 - p ^ 2) : ℂ) := ite_eq_left hs.le
    let E := M.ρ₁ * M.α₁ ^ 2 * Real.sqrt (1 / M.α₁ ^ 2 - p ^ 2)
    have hE : 0 < E := mul_pos (mul_pos hρ (pow_pos ha 2))
      (Real.sqrt_pos.mpr (by linarith only [hs]))
    have hf := congrArg flux ((welded_iff M hω p r).mp hw)
    rw [flux_upper M p r _ hq, flux_lower, re_vslow hb hp, re_vslow hc hp, re_vslow hd hp] at hf
    have cancel (a b c : ℝ) : E * (a / E * b * c) = a * b * c := by
      rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hE.ne']
    dsimp only
    apply mul_left_cancel₀ hE.ne'
    rw [mul_add, mul_add, mul_add, mul_one, cancel, cancel, cancel]
    unfold E
    linear_combination -hf
  · intro ω r hω hw
    obtain ⟨hx, hz, ht, hn⟩ := normal_contact M r ((welded_iff M hω 0 r).mp hw)
    have hS := Complex.ofReal_ne_zero.mpr (add_pos (mul_pos hρ hb) (mul_pos hσ hd)).ne'
    have hr : r 1 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hS
      rw [Complex.ofReal_add]
      linear_combination ht - ((M.ρ₂ * M.β₂ : ℝ) : ℂ) * hx
    exact ⟨hr, by rw [← hx, hr, neg_zero], normal_p (mul_pos hρ ha) (mul_pos hσ hc) hz hn⟩

end

end WantedExt.EarthScience.SeismicWavesSourcesFreeOscillationsWanted
