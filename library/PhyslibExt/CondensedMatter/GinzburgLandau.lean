/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Space.Derivatives.Grad
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Ginzburg–Landau free energy of a superconductor

## i. Overview

The Ginzburg–Landau model of a superconductor in a bounded region `Ω ⊆ ℝ³` has a complex
order parameter `ψ : Space → ℂ`, minimally coupled to a magnetic vector potential
`A : Space → EuclideanSpace ℝ (Fin 3)`, and a prescribed applied field `Bₐ`.  With the
covariant derivative `D = -iħ∇ - q*A`, the Gibbs free-energy functional is
`𝒢[ψ, A] = ∫_Ω (α|ψ|² + (β/2)|ψ|⁴ + |Dψ|²/(2m*) + |∇×A - Bₐ|²/(2μ₀))`.

This module defines the parameters, the covariant derivative, the energy density, the functional
`𝒢`, the supercurrent and the notion of a stationary point of `𝒢`, together with the
characteristic quantities of the uniform condensate for `α < 0`: its density `-α/β`, the coherence
length `ħ/√(2m*|α|)`, the penetration depth `√(m*β/(μ₀(q*)²|α|))`, the thermodynamic critical
field `√(μ₀α²/β)` and the Ginzburg–Landau parameter `κ = λ/ξ`.  It proves the gauge invariance of
the functional and of the supercurrent, and relates the characteristic quantities to the uniform
condensate.

## ii. Key results

- `freeEnergy_gauge_invariant` : the functional is unchanged under `ψ ↦ exp(iq*χ/ħ) ψ`,
  `A ↦ A + ∇χ`, for a smooth gauge function `χ`.
- `supercurrent_gauge_invariant` : so is the supercurrent.
- `ginzburgLandauParameter_eq` : `κ = (m*/(ħ|q*|)) √(2β/μ₀)`, independent of `α`.
- `penetrationDepth_eq_london` : the penetration depth is the London depth of the condensate
  density, `√(m*/(μ₀ n (q*)²))` with `n = -α/β`.
- `freeEnergyDensity_uniform` : the uniform condensate lowers the energy density by
  `B_c²/(2μ₀)`.
- `supercurrent_uniform` : for uniform `ψ`, the supercurrent is the London current
  `-A/(μ₀λ²)`.

## iii. Table of contents

- A. The setting and the free-energy functional
- B. The supercurrent and stationary points
- C. Gauge invariance
- D. The uniform condensate and the characteristic quantities

## iv. References

* [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
  (pp. 1, 2, 5, 6, 7, 9; Eqs. (4), (5), (26), (29)–(33), (37))][leggett2008ginzburglandau].
-/

open MeasureTheory
open scoped ContDiff

namespace PhyslibExt.CondensedMatter

namespace GinzburgLandau

/-! ## A. The setting and the free-energy functional -/

/-- **Parameters of the Ginzburg–Landau model.** The reduced Planck constant `ħ`, the vacuum
permeability `μ₀`, the effective mass `m*` of a charge carrier and the quartic coefficient `β`
are positive, the effective charge `q*` is nonzero (`2e` for Cooper pairs), and the quadratic
coefficient `α` is real (negative below the critical temperature).

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(p. 1 and Eq. (4))][leggett2008ginzburglandau], where `m*` is the electron mass `m` and `q*` is
`2e`.  The source states `α, β > 0` above `T_c`, `α < 0` below it and `β` constant near `T_c`
(p. 1); it does not state that `ħ`, `μ₀` and `m*` are positive or that `q*` is nonzero. -/
public structure Parameters where
  /-- The reduced Planck constant `ħ`. -/
  hbar : ℝ
  /-- The vacuum permeability `μ₀`. -/
  mu0 : ℝ
  /-- The effective mass `m*`. -/
  mStar : ℝ
  /-- The quartic coefficient `β`. -/
  beta : ℝ
  /-- The effective charge `q*`. -/
  qStar : ℝ
  /-- The quadratic coefficient `α`. -/
  alpha : ℝ
  hbar_pos : 0 < hbar
  mu0_pos : 0 < mu0
  mStar_pos : 0 < mStar
  beta_pos : 0 < beta
  qStar_ne_zero : qStar ≠ 0

/-- **Covariant derivative.** The `i`-th component of `(-iħ∇ - q*A) ψ` for an order parameter
`ψ : Space → ℂ` and a vector potential `A`, with the spatial derivative `∂ᵢ` taken along the
`i`-th coordinate axis.  As in Mathlib, a derivative (here and in the curl and the supercurrent
below) is `0` at a point where the function is not differentiable.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(Eq. (4), p. 2, and the minimal coupling of Eq. (26), p. 5)][leggett2008ginzburglandau], where
the operator is written `-iħ∇ - 2eA` and, on p. 5, `∇ - 2ieA/ħ`. -/
@[expose] public noncomputable def covariantDerivative (P : Parameters)
    (A : Space → EuclideanSpace ℝ (Fin 3)) (ψ : Space → ℂ) (i : Fin 3) : Space → ℂ :=
  fun x => -(Complex.I * (P.hbar : ℂ)) * Space.deriv i ψ x - ((P.qStar * A x i : ℝ) : ℂ) * ψ x

/-- **Free-energy density of the Ginzburg–Landau functional** at the point `x`:
`α|ψ|² + (β/2)|ψ|⁴ + |(-iħ∇ - q*A)ψ|²/(2m*) + |∇×A - Bₐ|²/(2μ₀)`.  The squared modulus of the
vector `(-iħ∇ - q*A)ψ` is the sum of the squared moduli of its three components.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(Eq. (4), p. 2)][leggett2008ginzburglandau], which has the functional for zero applied field,
`Bₐ = 0`; the source does not state the applied field `Bₐ`. -/
@[expose] public noncomputable def freeEnergyDensity (P : Parameters)
    (Bₐ : Space → EuclideanSpace ℝ (Fin 3)) (ψ : Space → ℂ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) : ℝ :=
  P.alpha * ‖ψ x‖ ^ 2 + P.beta / 2 * ‖ψ x‖ ^ 4 +
    (∑ i, ‖covariantDerivative P A ψ i x‖ ^ 2) / (2 * P.mStar) +
    ‖Space.curl A x - Bₐ x‖ ^ 2 / (2 * P.mu0)

/-- **The Ginzburg–Landau Gibbs free-energy functional** `𝒢[ψ, A]` on the region `Ω`: the integral
of `freeEnergyDensity` over `Ω` with respect to Lebesgue measure.  As for every Bochner integral,
its value is `0` when the density is not integrable over `Ω`.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(Eq. (4), p. 2)][leggett2008ginzburglandau], for `Bₐ = 0`; the source does not state the applied
field `Bₐ`. -/
@[expose] public noncomputable def freeEnergy (P : Parameters) (Ω : Set Space)
    (Bₐ : Space → EuclideanSpace ℝ (Fin 3)) (ψ : Space → ℂ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ x in Ω, freeEnergyDensity P Bₐ ψ A x

/-! ## B. The supercurrent and stationary points -/

/-- **Supercurrent density** `J_s = (q*ħ/m*) Im(ψ̄ ∇ψ) - ((q*)²/m*) |ψ|² A`.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(Eq. (5), p. 2, and Eq. (31), p. 5)][leggett2008ginzburglandau], the same current written as
`(q*/m*) Re (ψ̄ (-iħ∇ - q*A) ψ)`, which `supercurrent_apply` proves here.  Up to the factor `q*`
this is the probability current `WantedExt.Physics.ProbabilityCurrentContinuity.current` of
`MathlibExt.Physics.ProbabilityCurrentContinuity`, which is not reused because it is defined on
`ℝ × (Fin d → ℝ)` and not on `Space`. -/
@[expose] public noncomputable def supercurrent (P : Parameters) (ψ : Space → ℂ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    P.qStar * P.hbar / P.mStar * (starRingEnd ℂ (ψ x) * Space.deriv i ψ x).im -
      P.qStar ^ 2 / P.mStar * ‖ψ x‖ ^ 2 * A x i

/-- **The covariant Laplacian** `(-iħ∇ - q*A)² ψ = ∑ᵢ Dᵢ (Dᵢ ψ)` of the order parameter.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(Eq. (29), p. 5)][leggett2008ginzburglandau], where the term is `-γ (∇ - 2ieA/ħ)² Ψ` with
`γ = ħ²/2m`, which is `(-iħ∇ - 2eA)² Ψ / (2m)`. -/
@[expose] public noncomputable def covariantLaplacian (P : Parameters)
    (A : Space → EuclideanSpace ℝ (Fin 3)) (ψ : Space → ℂ) (x : Space) : ℂ :=
  ∑ i, covariantDerivative P A (covariantDerivative P A ψ i) i x

/-- **Stationary point of the free-energy functional.** The pair `(ψ, A)` is stationary for `𝒢`
on `Ω` when, for every smooth perturbation `(φ, a)` of the order parameter and of the vector
potential, the function `t ↦ 𝒢[ψ + t φ, A + t a]` has derivative `0` at `t = 0`.  The derivative
is required to exist, so that this is the vanishing of the first variation.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(p. 2 before Eq. (5), and p. 5 before Eq. (29))][leggett2008ginzburglandau], which obtains the
equations by differentiating the free energy functionally with respect to `Ψ` and `A`.  The source
does not define stationarity; varying over every smooth `(φ, a)` on all of space, not only over
those vanishing on the boundary, is this declaration's reading of the natural boundary
conditions. -/
@[expose] public def IsStationary (P : Parameters) (Ω : Set Space)
    (Bₐ : Space → EuclideanSpace ℝ (Fin 3)) (ψ : Space → ℂ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ (φ : Space → ℂ) (a : Space → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ a →
    HasDerivAt (fun t : ℝ => freeEnergy P Ω Bₐ (ψ + t • φ) (A + t • a)) 0 0

/-! ## C. Gauge invariance -/

/-- **Gauge phase** `exp (i q* χ / ħ)` of a gauge function `χ : Space → ℝ`.

This is the transformation of the page "Ginzburg–Landau free-energy functional and characteristic
lengths of a superconductor"; the source does not state it. -/
@[expose] public noncomputable def gaugePhase (P : Parameters) (χ : Space → ℝ) (x : Space) : ℂ :=
  Complex.exp (Complex.I * ((P.qStar / P.hbar * χ x : ℝ) : ℂ))

/-- **Gauge-transformed order parameter** `ψ ↦ exp (i q* χ / ħ) ψ`.

This is the transformation of the page "Ginzburg–Landau free-energy functional and characteristic
lengths of a superconductor"; the source does not state it. -/
@[expose] public noncomputable def gaugeOrderParameter (P : Parameters) (χ : Space → ℝ)
    (ψ : Space → ℂ) : Space → ℂ :=
  fun x => gaugePhase P χ x * ψ x

/-- **Gauge-transformed vector potential** `A ↦ A + ∇χ`.

This is the transformation of the page "Ginzburg–Landau free-energy functional and characteristic
lengths of a superconductor"; the source does not state it. -/
@[expose] public noncomputable def gaugePotential (χ : Space → ℝ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) : Space → EuclideanSpace ℝ (Fin 3) :=
  fun x => A x + Space.grad χ x

private theorem norm_gaugePhase (P : Parameters) (χ : Space → ℝ) (x : Space) :
    ‖gaugePhase P χ x‖ = 1 := by
  unfold gaugePhase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem hasFDerivAt_gaugePhase (P : Parameters) (χ : Space → ℝ) (x : Space)
    (hχ : DifferentiableAt ℝ χ x) :
    HasFDerivAt (gaugePhase P χ)
      (gaugePhase P χ x •
        Complex.I • Complex.ofRealCLM ∘SL ((P.qStar / P.hbar) • fderiv ℝ χ x)) x := by
  have h1 : HasFDerivAt (fun y => P.qStar / P.hbar * χ y)
      ((P.qStar / P.hbar) • fderiv ℝ χ x) x := hχ.hasFDerivAt.const_mul _
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp x h1
  have h3 := h2.const_mul Complex.I
  exact h3.cexp

private theorem deriv_gaugePhase (P : Parameters) (χ : Space → ℝ) (x : Space)
    (hχ : DifferentiableAt ℝ χ x) (i : Fin 3) :
    Space.deriv i (gaugePhase P χ) x =
      gaugePhase P χ x * (Complex.I * ((P.qStar / P.hbar * Space.deriv i χ x : ℝ) : ℂ)) := by
  rw [Space.deriv_eq, (hasFDerivAt_gaugePhase P χ x hχ).fderiv]
  simp [Space.deriv_eq]

private theorem deriv_gaugeOrderParameter (P : Parameters) (χ : Space → ℝ) (ψ : Space → ℂ)
    (x : Space) (hψ : DifferentiableAt ℝ ψ x) (hχ : DifferentiableAt ℝ χ x) (i : Fin 3) :
    Space.deriv i (gaugeOrderParameter P χ ψ) x =
      gaugePhase P χ x * Space.deriv i ψ x + ψ x * Space.deriv i (gaugePhase P χ) x := by
  have hg : DifferentiableAt ℝ (gaugePhase P χ) x :=
    (hasFDerivAt_gaugePhase P χ x hχ).differentiableAt
  have h : gaugeOrderParameter P χ ψ = gaugePhase P χ * ψ := rfl
  rw [h, Space.deriv_eq, fderiv_mul hg hψ]
  simp [Space.deriv_eq]

/-- **The covariant derivative transforms covariantly:** `(-iħ∇ - q*(A + ∇χ))(e^{iq*χ/ħ} ψ) =
e^{iq*χ/ħ} (-iħ∇ - q*A) ψ`, at every point where `ψ` and `χ` are differentiable.

Proved here; the source does not state it. -/
public theorem covariantDerivative_gauge (P : Parameters) (χ : Space → ℝ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) (ψ : Space → ℂ) (x : Space)
    (hψ : DifferentiableAt ℝ ψ x) (hχ : DifferentiableAt ℝ χ x) (i : Fin 3) :
    covariantDerivative P (gaugePotential χ A) (gaugeOrderParameter P χ ψ) i x =
      gaugePhase P χ x * covariantDerivative P A ψ i x := by
  have hħ : (P.hbar : ℂ) ≠ 0 := by exact_mod_cast P.hbar_pos.ne'
  unfold covariantDerivative
  rw [deriv_gaugeOrderParameter P χ ψ x hψ hχ i, deriv_gaugePhase P χ x hχ i]
  have hgrad : gaugePotential χ A x i = A x i + Space.deriv i χ x := rfl
  rw [show gaugeOrderParameter P χ ψ x = gaugePhase P χ x * ψ x from rfl, hgrad]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The supercurrent is `(q*/m*) Re (ψ̄ (-iħ∇ - q*A) ψ)` componentwise.

Derived here: the equality of the form `(q*ħ/m*) Im (ψ̄ ∇ψ) - ((q*)²/m*) |ψ|² A` that
`supercurrent` has, as on the page, and the form of the source's Eqs. (5) and (31). -/
public lemma supercurrent_apply (P : Parameters) (ψ : Space → ℂ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) (i : Fin 3) :
    supercurrent P ψ A x i =
      P.qStar / P.mStar * (starRingEnd ℂ (ψ x) * covariantDerivative P A ψ i x).re := by
  unfold supercurrent covariantDerivative
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, zero_add, add_zero,
    one_mul, zero_sub, neg_zero, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **The supercurrent is gauge invariant:** `J_s` is the same for `(exp (i q* χ / ħ) ψ, A + ∇χ)`
as for `(ψ, A)`, at every point where `ψ` and `χ` are differentiable.

Proved here; the source does not state it. -/
public theorem supercurrent_gauge_invariant (P : Parameters) (χ : Space → ℝ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) (ψ : Space → ℂ) (x : Space)
    (hψ : DifferentiableAt ℝ ψ x) (hχ : DifferentiableAt ℝ χ x) :
    supercurrent P (gaugeOrderParameter P χ ψ) (gaugePotential χ A) x =
      supercurrent P ψ A x := by
  ext i
  rw [supercurrent_apply, supercurrent_apply, covariantDerivative_gauge P χ A ψ x hψ hχ i]
  have h : starRingEnd ℂ (gaugeOrderParameter P χ ψ x) * (gaugePhase P χ x *
      covariantDerivative P A ψ i x) =
      starRingEnd ℂ (ψ x) * covariantDerivative P A ψ i x := by
    have hn : starRingEnd ℂ (gaugePhase P χ x) * gaugePhase P χ x = 1 := by
      rw [Complex.conj_mul', norm_gaugePhase]
      simp
    change starRingEnd ℂ (gaugePhase P χ x * ψ x) * _ = _
    rw [map_mul]
    calc _ = (starRingEnd ℂ (gaugePhase P χ x) * gaugePhase P χ x) *
          (starRingEnd ℂ (ψ x) * covariantDerivative P A ψ i x) := by ring
      _ = _ := by rw [hn, one_mul]
  rw [h]

/-- **Gauge invariance of the energy density.** For a differentiable order parameter and
vector potential and a twice continuously differentiable gauge function `χ`, the density at
`(exp (i q* χ / ħ) ψ, A + ∇χ)` is the density at `(ψ, A)`.

Proved here; the source does not state it. -/
public theorem freeEnergyDensity_gauge_invariant (P : Parameters)
    (Bₐ : Space → EuclideanSpace ℝ (Fin 3)) (ψ : Space → ℂ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) (χ : Space → ℝ)
    (hψ : Differentiable ℝ ψ) (hA : Differentiable ℝ A) (hχ : ContDiff ℝ 2 χ) (x : Space) :
    freeEnergyDensity P Bₐ (gaugeOrderParameter P χ ψ) (gaugePotential χ A) x =
      freeEnergyDensity P Bₐ ψ A x := by
  have hχd : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hgrad : Differentiable ℝ (Space.grad χ) :=
    (Space.contDiff_grad (n := 1) hχ).differentiable (by norm_num)
  have hcurl : Space.curl (gaugePotential χ A) = Space.curl A := by
    have h : gaugePotential χ A = A + Space.grad χ := rfl
    rw [h, Space.curl_add A _ hA hgrad, Space.curl_of_grad_eq_zero χ hχ, add_zero]
  have hnorm : ‖gaugeOrderParameter P χ ψ x‖ = ‖ψ x‖ := by
    change ‖gaugePhase P χ x * ψ x‖ = _
    rw [norm_mul, norm_gaugePhase, one_mul]
  have hsum : ∑ i, ‖covariantDerivative P (gaugePotential χ A) (gaugeOrderParameter P χ ψ) i x‖
      ^ 2 = ∑ i, ‖covariantDerivative P A ψ i x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covariantDerivative_gauge P χ A ψ x (hψ x) (hχd x) i, norm_mul, norm_gaugePhase,
      one_mul]
  unfold freeEnergyDensity
  rw [hnorm, hsum, hcurl]

/-- **Gauge invariance of the Ginzburg–Landau functional.** For a measurable region `Ω`, a
differentiable order parameter `ψ` and vector potential `A`, and a twice continuously
differentiable gauge function `χ`, `𝒢[exp (i q* χ / ħ) ψ, A + ∇χ] = 𝒢[ψ, A]`.  Nothing is
assumed about `Ω` beyond measurability, since the invariance holds at every point.

Proved here; the source does not state it. -/
public theorem freeEnergy_gauge_invariant (P : Parameters) (Ω : Set Space) (hΩ : MeasurableSet Ω)
    (Bₐ : Space → EuclideanSpace ℝ (Fin 3)) (ψ : Space → ℂ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) (χ : Space → ℝ)
    (hψ : Differentiable ℝ ψ) (hA : Differentiable ℝ A) (hχ : ContDiff ℝ 2 χ) :
    freeEnergy P Ω Bₐ (gaugeOrderParameter P χ ψ) (gaugePotential χ A) =
      freeEnergy P Ω Bₐ ψ A := by
  unfold freeEnergy
  exact setIntegral_congr_fun hΩ fun x _ =>
    freeEnergyDensity_gauge_invariant P Bₐ ψ A χ hψ hA hχ x

/-! ## D. The uniform condensate and the characteristic quantities -/

/-- **Condensate density** `|ψ₀|² = -α/β` of the uniform zero-field state; it is positive for
`α < 0`.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(Eq. (33), p. 6)][leggett2008ginzburglandau].  The equation is printed there as `Ψ = -α(T)/β`,
without a modulus or a square; that it is the density `|Ψ|² = -α/β` is read from the energy
`F = F_n - α²/(2β)` printed on the next line. -/
@[expose] public noncomputable def condensateDensity (P : Parameters) : ℝ :=
  -P.alpha / P.beta

/-- **Coherence length** `ξ_GL = ħ / √(2 m* |α|)`; meaningful for `α < 0`.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(p. 1 and Eq. (37), p. 7)][leggett2008ginzburglandau].  Page 1 defines the healing length
`ξ(T) = (γ₀ / |α₀ (T - T_c)|)^(1/2)`, with the modulus, and `γ₀ = ħ²/2m`; Eq. (37) calls it the
coherence length and prints `(γ/α(T))^(1/2)`, without the modulus. -/
@[expose] public noncomputable def coherenceLength (P : Parameters) : ℝ :=
  P.hbar / Real.sqrt (2 * P.mStar * |P.alpha|)

/-- **Penetration depth** `λ_GL = √(m* β / (μ₀ (q*)² |α|))`; meaningful for `α < 0`.

Derived here: `penetrationDepth_eq_london` writes it as the London depth of the condensate
density, and `supercurrent_uniform` shows that it governs the London current. -/
@[expose] public noncomputable def penetrationDepth (P : Parameters) : ℝ :=
  Real.sqrt (P.mStar * P.beta / (P.mu0 * P.qStar ^ 2 * |P.alpha|))

/-- **Thermodynamic critical field** `B_c = √(μ₀ α² / β)`.

Derived here: `freeEnergyDensity_uniform` shows that the uniform condensate lowers the energy
density by `B_c² / (2μ₀)`. -/
@[expose] public noncomputable def criticalField (P : Parameters) : ℝ :=
  Real.sqrt (P.mu0 * P.alpha ^ 2 / P.beta)

/-- **Ginzburg–Landau parameter** `κ_GL = λ_GL / ξ_GL`.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(p. 9)][leggett2008ginzburglandau], which defines `κ ≡ λ/ξ`. -/
@[expose] public noncomputable def ginzburgLandauParameter (P : Parameters) : ℝ :=
  penetrationDepth P / coherenceLength P

/-- Below the critical temperature (`α < 0`) the condensate density is positive.

Derived here. -/
public lemma condensateDensity_pos (P : Parameters) (hα : P.alpha < 0) : 0 < condensateDensity P :=
  div_pos (neg_pos.mpr hα) P.beta_pos

/-- For `α < 0` the coherence length is positive.

Derived here. -/
public lemma coherenceLength_pos (P : Parameters) (hα : P.alpha < 0) : 0 < coherenceLength P := by
  unfold coherenceLength
  have h : 0 < 2 * P.mStar * |P.alpha| :=
    mul_pos (mul_pos two_pos P.mStar_pos) (abs_pos.mpr hα.ne)
  exact div_pos P.hbar_pos (Real.sqrt_pos.mpr h)

/-- For `α < 0` the penetration depth is positive.

Derived here. -/
public lemma penetrationDepth_pos (P : Parameters) (hα : P.alpha < 0) : 0 < penetrationDepth P := by
  unfold penetrationDepth
  have hq : 0 < P.qStar ^ 2 := by
    have := P.qStar_ne_zero
    positivity
  have h : 0 < P.mStar * P.beta / (P.mu0 * P.qStar ^ 2 * |P.alpha|) :=
    div_pos (mul_pos P.mStar_pos P.beta_pos)
      (mul_pos (mul_pos P.mu0_pos hq) (abs_pos.mpr hα.ne))
  exact Real.sqrt_pos.mpr h

/-- For `α < 0` the thermodynamic critical field is positive.

Derived here. -/
public lemma criticalField_pos (P : Parameters) (hα : P.alpha < 0) : 0 < criticalField P := by
  unfold criticalField
  have hα2 : 0 < P.alpha ^ 2 := by
    have := hα.ne
    positivity
  have h : 0 < P.mu0 * P.alpha ^ 2 / P.beta :=
    div_pos (mul_pos P.mu0_pos hα2) P.beta_pos
  exact Real.sqrt_pos.mpr h

/-- **The Ginzburg–Landau parameter** is `κ = (m*/(ħ|q*|)) √(2β/μ₀)`, which does not depend on
`α`.  It is stated for `α < 0` and is false at `α = 0`, where `κ = 0/0 = 0` in Lean.

Derived here; the source does not state it. -/
public lemma ginzburgLandauParameter_eq (P : Parameters) (hα : P.alpha < 0) :
    ginzburgLandauParameter P =
      P.mStar / (P.hbar * |P.qStar|) * Real.sqrt (2 * P.beta / P.mu0) := by
  have hq : 0 < |P.qStar| := abs_pos.mpr P.qStar_ne_zero
  have hα' : 0 < |P.alpha| := abs_pos.mpr hα.ne
  have hm := P.mStar_pos
  have hh := P.hbar_pos
  have hb := P.beta_pos
  have hμ := P.mu0_pos
  have hκ : 0 ≤ ginzburgLandauParameter P :=
    (div_pos (penetrationDepth_pos P hα) (coherenceLength_pos P hα)).le
  have hR : 0 ≤ P.mStar / (P.hbar * |P.qStar|) * Real.sqrt (2 * P.beta / P.mu0) := by
    positivity
  refine (sq_eq_sq₀ hκ hR).mp ?_
  have hq2 : 0 < P.qStar ^ 2 := by
    have := P.qStar_ne_zero
    positivity
  have h1 : penetrationDepth P ^ 2 = P.mStar * P.beta / (P.mu0 * P.qStar ^ 2 * |P.alpha|) := by
    unfold penetrationDepth
    rw [Real.sq_sqrt]
    positivity
  have h2 : coherenceLength P ^ 2 = P.hbar ^ 2 / (2 * P.mStar * |P.alpha|) := by
    unfold coherenceLength
    rw [div_pow, Real.sq_sqrt]
    positivity
  have h3 : (P.mStar / (P.hbar * |P.qStar|) * Real.sqrt (2 * P.beta / P.mu0)) ^ 2 =
      P.mStar ^ 2 / (P.hbar ^ 2 * P.qStar ^ 2) * (2 * P.beta / P.mu0) := by
    rw [mul_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt]
    positivity
  unfold ginzburgLandauParameter
  rw [div_pow, h1, h2, h3]
  field_simp

/-- **The penetration depth is the London depth of the condensate:** `λ_GL = √(m*/(μ₀ n (q*)²))`
with `n = -α/β`, the form of the penetration depth in the London model.  It is stated for
`α < 0`, where `|α| = -α`.

Derived here; the source does not state it. -/
public lemma penetrationDepth_eq_london (P : Parameters) (hα : P.alpha < 0) :
    penetrationDepth P = Real.sqrt (P.mStar / (P.mu0 * condensateDensity P * P.qStar ^ 2)) := by
  unfold penetrationDepth condensateDensity
  rw [abs_of_neg hα]
  congr 1
  have := P.qStar_ne_zero
  have := P.beta_pos.ne'
  have := hα.ne
  have := P.mu0_pos.ne'
  field_simp

/-- **The uniform condensate lowers the energy density by `B_c² / (2μ₀)`.** For a uniform order
parameter `c` of density `‖c‖² = -α/β`, with zero vector potential and zero applied field, the
energy density is `-B_c² / (2μ₀)` at every point.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(p. 6, the line after Eq. (33))][leggett2008ginzburglandau], for the energy `-α²/(2β)` of the
uniform state relative to the normal state; that this equals `-B_c²/(2μ₀)` is derived here. -/
public theorem freeEnergyDensity_uniform (P : Parameters) (c : ℂ)
    (hc : ‖c‖ ^ 2 = condensateDensity P) (x : Space) :
    freeEnergyDensity P 0 (fun _ => c) 0 x = -(criticalField P) ^ 2 / (2 * P.mu0) := by
  have hβ := P.beta_pos
  have hμ := P.mu0_pos
  have hBc : criticalField P ^ 2 = P.mu0 * P.alpha ^ 2 / P.beta := by
    unfold criticalField
    exact Real.sq_sqrt (by positivity)
  have h4 : ‖c‖ ^ 4 = (‖c‖ ^ 2) ^ 2 := by ring
  unfold freeEnergyDensity covariantDerivative
  simp only [Space.deriv_const, Space.curl_zero, Pi.zero_apply, WithLp.ofLp_zero, mul_zero,
    sub_zero, Complex.ofReal_zero, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_div, add_zero]
  rw [h4, hc, hBc]
  unfold condensateDensity
  field_simp
  ring

/-- **The London equation.** For `α < 0` and a uniform order parameter `c` of density
`‖c‖² = -α/β`, the supercurrent is `J_s = -A / (μ₀ λ_GL²)`.

Source: [A. J. Leggett, *PHYS598 Lecture 10: Ginzburg–Landau Theory: Simple Applications*
(p. 2, after Eq. (5))][leggett2008ginzburglandau], for `J_s = -((q*)²/m*)|ψ|² A` with a uniform
order parameter; the form with `λ_GL` is derived here. -/
public theorem supercurrent_uniform (P : Parameters) (hα : P.alpha < 0) (c : ℂ)
    (hc : ‖c‖ ^ 2 = condensateDensity P) (A : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) :
    supercurrent P (fun _ => c) A x = -(1 / (P.mu0 * penetrationDepth P ^ 2)) • A x := by
  have hμ := P.mu0_pos
  have hm := P.mStar_pos
  have hq : 0 < P.qStar ^ 2 := by
    have := P.qStar_ne_zero
    positivity
  have hlam : penetrationDepth P ^ 2 =
      P.mStar * P.beta / (P.mu0 * P.qStar ^ 2 * |P.alpha|) := by
    unfold penetrationDepth
    exact Real.sq_sqrt (by have := P.beta_pos; have := abs_pos.mpr hα.ne; positivity)
  ext i
  unfold supercurrent
  simp only [Space.deriv_const, mul_zero, Complex.zero_im, zero_sub, PiLp.smul_apply,
    smul_eq_mul, hc]
  rw [hlam, abs_of_neg hα]
  unfold condensateDensity
  have := P.beta_pos.ne'
  have := hα.ne
  field_simp

end GinzburgLandau

end PhyslibExt.CondensedMatter
