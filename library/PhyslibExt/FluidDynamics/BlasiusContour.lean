/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import MathlibExt.Analysis.Complex.WindingNumber
public import PhyslibExt.FluidDynamics.IdealAirfoilModels
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Blasius force and pitching-moment theorem for a general body contour

## i. Overview

For a body bounded by a closed curve $C$, the pressure force and the pitching moment about the
origin are curve integrals along $C$ of the 1-forms $-p\,dy$, $p\,dx$ and $p\,(x\,dx + y\,dy)$.
Under Bernoulli's law and the streamline condition they are the Blasius contour integrals of
$W(z)^2$ and $z W(z)^2$.

The circular-cylinder case is in `PhyslibExt.FluidDynamics.IdealAirfoilModels`:
`FluidDynamics.IdealAirfoilModels.BlasiusForce.blasiusForce` is the Blasius force on a circle,
and `FluidDynamics.IdealAirfoilModels.CylinderPressure.blasiusForce_eq_surfaceForce` identifies it
with the surface-pressure force of the cylinder. This module treats a general piecewise-$C^1$
contour and adds the pitching moment.

## ii. Key results

- `FluidDynamics.IdealAirfoilModels.BlasiusContour.pressureForceX` and `pressureForceY`: the
  components of the pressure force on the body bounded by a loop, the curve integrals of
  $-p\,dy$ and $p\,dx$.
- `FluidDynamics.IdealAirfoilModels.BlasiusContour.pitchingMoment`: the pitching moment about
  the origin, the curve integral of $p\,(x\,dx + y\,dy)$.
- `FluidDynamics.IdealAirfoilModels.BlasiusContour.blasius_force_and_moment`: the Blasius
  contour-integral force and pitching-moment theorem, for a compact body $K$ bounded by a
  positively oriented piecewise-$C^1$ simple closed curve $C$, a complex velocity $W$ holomorphic
  off $K$ and continuous up to $C$, a pressure continuous up to $C$ that satisfies Bernoulli's
  law off $K$, a density $\rho > 0$, and $C$ a streamline.

## iii. Table of contents

- A. Pressure force and pitching moment on a contour
- B. The Blasius force and moment theorem

## iv. References

- The sources that the repository page credits are listed in the docstring of
  `blasius_force_and_moment`.

## A. Pressure force and pitching moment on a contour
-/

@[expose] public section

namespace FluidDynamics.IdealAirfoilModels.BlasiusContour

open Complex MeasureTheory Set

/-- **The $x$-component of the pressure force on a body contour.** For a positively oriented
(counterclockwise) simple closed curve $C$ bounding the body, given by a loop $\gamma$, and a
pressure field $p : \mathbb{C} \to \mathbb{R}$, the $x$-component of the net pressure force exerted
on the body is $F_x = \oint_C -p\,dy$, the curve integral along $C$ of the 1-form $-p\,dy$:
along $C$ the pressure force element pushing into the body is $(dF_x, dF_y) = p\,(-dy, dx)$.
For a clockwise loop the same integral is $-F_x$. This notion for a loop is introduced here. -/
noncomputable def pressureForceX {z₀ : ℂ} (γ : Path z₀ z₀) (p : ℂ → ℝ) : ℝ :=
  ∫ᶜ z in γ, (-p z) • imCLM

/-- **The $y$-component of the pressure force on a body contour.** For a positively oriented
(counterclockwise) simple closed curve $C$ bounding the body, given by a loop $\gamma$, and a
pressure field $p : \mathbb{C} \to \mathbb{R}$, the $y$-component of the net pressure force exerted
on the body is $F_y = \oint_C p\,dx$, the curve integral along $C$ of the 1-form $p\,dx$: along
$C$ the pressure force element pushing into the body is $(dF_x, dF_y) = p\,(-dy, dx)$. For a
clockwise loop the same integral is $-F_y$. This notion for a loop is introduced here. -/
noncomputable def pressureForceY {z₀ : ℂ} (γ : Path z₀ z₀) (p : ℂ → ℝ) : ℝ :=
  ∫ᶜ z in γ, p z • reCLM

/-- **The pitching moment of the pressure on a body contour.** For a positively oriented
(counterclockwise) simple closed curve $C$ bounding the body, given by a loop $\gamma$, and a
pressure field $p : \mathbb{C} \to \mathbb{R}$, the counterclockwise pitching moment about the
origin of the pressure force on the body is $M_0 = \oint_C p\,(x\,dx + y\,dy)$, the curve
integral along $C$ of the 1-form $p\,(x\,dx + y\,dy)$ at $z = x + iy$: the force element
$(dF_x, dF_y) = p\,(-dy, dx)$ at $z$ has moment $x\,dF_y - y\,dF_x = p\,(x\,dx + y\,dy)$. For a
clockwise loop the same integral is $-M_0$. This notion for a loop is introduced here. -/
noncomputable def pitchingMoment {z₀ : ℂ} (γ : Path z₀ z₀) (p : ℂ → ℝ) : ℝ :=
  ∫ᶜ z in γ, p z • (z.re • reCLM + z.im • imCLM)

/-! ## B. The Blasius force and moment theorem -/

/-- The fundamental theorem of calculus on a partition: if `F` is continuous and has derivative
`F'` inside each piece `(τ i, τ (i + 1))`, with `F'` integrable on each piece, then the integral of
`F'` from `τ 0` to `τ k` is `F (τ k) - F (τ 0)`. -/
private lemma integral_eq_sub_of_pieces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k : ℕ} {τ : ℕ → ℝ} (hle : ∀ i < k, τ i ≤ τ (i + 1)) {F F' : ℝ → E}
    (hF : Continuous F) (hd : ∀ i < k, ∀ t ∈ Ioo (τ i) (τ (i + 1)), HasDerivAt F (F' t) t)
    (hi : ∀ i < k, IntervalIntegrable F' volume (τ i) (τ (i + 1))) :
    ∫ t in τ 0..τ k, F' t = F (τ k) - F (τ 0) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals hi,
    ← Finset.sum_range_sub (fun i => F (τ i))]
  refine Finset.sum_congr rfl fun i hi' => ?_
  have hik := Finset.mem_range.1 hi'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hle i hik) hF.continuousOn
    (hd i hik) (hi i hik)

/-- A continuous linear map preserves interval integrability. -/
private lemma intervalIntegrable_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun t => L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

/-- **Blasius contour-integral force and pitching-moment theorem.** Let $\rho > 0$ be a constant
fluid density, let $K \subset \mathbb{C}$ be a compact body bounded by a positively oriented
(counterclockwise) piecewise-$C^1$ simple closed curve $C = \partial K$, and let
$W(z) = u(x,y) - iv(x,y)$ be holomorphic on the open exterior domain $\mathbb{C} \setminus K$ and
continuous up to $C$. Assume steady inviscid incompressible irrotational flow with zero body
force, so the pressure $p$ satisfies Bernoulli's law $p + \frac{1}{2}\rho|W|^2 = p_0$ (constant)
throughout $\mathbb{C} \setminus K$, and assume the body boundary $C$ is a streamline (no
penetration: $\operatorname{Im}(W(z)\,dz) = u\,dy - v\,dx = 0$ along $C$). Then the net fluid
pressure force $(F_x, F_y)$ exerted on $K$ and the counterclockwise pitching moment $M_0$ about
the origin $z = 0$ satisfy $F_x - iF_y = \frac{i\rho}{2}\oint_C W(z)^2\,dz$ and
$M_0 = \operatorname{Re}\left(-\frac{\rho}{2}\oint_C z\,W(z)^2\,dz\right)$.

Conventions: $C$ is a loop $\gamma$ on $[0, 1]$ whose range is the frontier of $K$;
piecewise-$C^1$ is `Path.IsPiecewiseC1` ($C^1$ on each closed piece of a subdivision
$0 = \tau_0 \le \dots \le \tau_k = 1$), simple means injective on $[0, 1)$, and positively
oriented means that the winding number `Complex.windingNumber γ w` is $1$ for every interior
point $w$ of $K$. A contour integral $\oint_C f(z)\,dz$ is the curve integral
of the 1-form $f(z)\,dz$, the force and the moment are `pressureForceX`, `pressureForceY` and
`pitchingMoment`, and the streamline condition is
$\operatorname{Im}(W(\gamma(t))\,\gamma'(t)) = 0$ for $t \in [0, 1]$, with $\gamma'(t) = 0$
where $\gamma$ has no derivative. The flow assumptions enter through Bernoulli's law, which is
assumed directly. The pressure is taken to be continuous up to $C$, so that its values on $C$
are those of the fluid; this is introduced here. The density bound $\rho > 0$, the compactness
of $K$, the simplicity and the orientation of $C$ and the holomorphy of $W$ are the page's
hypotheses, which the proof does not use: both identities follow along $C$ from Bernoulli's
law, the streamline condition and the closedness of $C$. The page's closing remark, that
Cauchy's theorem lets $C$ be deformed to any positively oriented closed contour enclosing $K$ in
$\mathbb{C} \setminus K$, is not formalized here.

Source: as stated on the repository page
`graph/roadmap/Physics/fluid-mechanics/thin-airfoil-theory/`
`blasius-contour-force-and-moment-theorem.md`, which credits [G. K. Batchelor,
*An Introduction to Fluid Dynamics* (Chapter 6, pp. 406–415)][batchelor1967fluid] (not read;
unverified).

The page also credits, with no full reference (no DOI or public link), H. Blasius,
*Funktionentheoretische Methoden in der Hydrodynamik*, Zeitschrift für Mathematik und Physik 58,
90–110 (1910) (not read; unverified).

The page also credits, with no full reference (no DOI or public link), L. M. Milne-Thomson,
*Theoretical Hydrodynamics*, 5th ed. (Macmillan, 1968), Section 6.41 (not read; unverified). -/
theorem blasius_force_and_moment {ρ p₀ : ℝ} {K : Set ℂ} {z₀ : ℂ} (γ : Path z₀ z₀)
    {W : ℂ → ℂ} {p : ℂ → ℝ} (_hρ : 0 < ρ) (_hK : IsCompact K)
    (hγ : γ.IsPiecewiseC1)
    (_hsimple : InjOn γ {t | (t : ℝ) < 1}) (hC : range γ = frontier K)
    (_hpos : ∀ w ∈ interior K, windingNumber γ w = 1)
    (_hW : DifferentiableOn ℂ W Kᶜ) (hWc : ContinuousOn W (closure Kᶜ))
    (hp : ContinuousOn p (closure Kᶜ)) (hB : ∀ z ∈ Kᶜ, p z + ρ * ‖W z‖ ^ 2 / 2 = p₀)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, (W (γ.extend t) * deriv γ.extend t).im = 0) :
    ((pressureForceX γ p : ℂ) - I * pressureForceY γ p =
        I * ρ / 2 * (∫ᶜ z in γ, (W z ^ 2) • (1 : ℂ →L[ℂ] ℂ))) ∧
      pitchingMoment γ p = (-(ρ / 2 : ℂ) * (∫ᶜ z in γ, (z * W z ^ 2) • (1 : ℂ →L[ℂ] ℂ))).re := by
  obtain ⟨k, τ, hmono, h0, h1, hpc⟩ := hγ
  have hle : ∀ i < k, τ i ≤ τ (i + 1) := fun i _ => hmono (Nat.le_succ i)
  set g := γ.extend with hg_def
  have hgc : Continuous g := γ.continuous_extend
  have hcl : ∀ t, g t ∈ closure Kᶜ := by
    intro t
    have h : g t ∈ range γ := by rw [← γ.extend_range]; exact mem_range_self t
    rw [hC, frontier_eq_closure_inter_closure] at h
    exact h.2
  -- Bernoulli's law up to `C`, by continuity
  have hB' : ∀ z ∈ closure Kᶜ, p z = p₀ - ρ * ‖W z‖ ^ 2 / 2 := by
    have hcont : ContinuousOn (fun z => p z + ρ * ‖W z‖ ^ 2 / 2) (closure Kᶜ) :=
      hp.add ((((continuous_norm.comp_continuousOn hWc).pow 2).const_smul ρ).div_const 2)
    have heq := Set.EqOn.of_subset_closure (f := fun z => p z + ρ * ‖W z‖ ^ 2 / 2)
      (g := fun _ => p₀) hB hcont continuousOn_const subset_closure subset_rfl
    intro z hz
    have := heq hz
    simp only at this
    linarith
  have hWg : Continuous fun t => W (g t) := hWc.comp_continuous hgc hcl
  have hpg : Continuous fun t => p (g t) := hp.comp_continuous hgc hcl
  -- the derivative inside the pieces, and its integrability
  have hder : ∀ i < k, ∀ t ∈ Ioo (τ i) (τ (i + 1)), HasDerivAt g (deriv g t) t := by
    intro i hi t ht
    exact (((hpc i hi).differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hintp : ∀ i < k, IntervalIntegrable (deriv g) volume (τ i) (τ (i + 1)) := by
    intro i hi
    rcases (hle i hi).eq_or_lt with heq | hlt
    · rw [heq]
    have hc := (hpc i hi).continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    refine (ContinuousOn.intervalIntegrable_of_Icc hlt.le hc).congr_ae ?_
    rw [uIoc_of_le hlt.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hint : IntervalIntegrable (deriv g) volume 0 1 := by
    simpa [h0, h1] using IntervalIntegrable.trans_iterate hintp
  have hmul : ∀ φ : ℝ → ℂ, Continuous φ →
      IntervalIntegrable (fun t => φ t * deriv g t) volume 0 1 :=
    fun φ hφ => hint.continuousOn_mul hφ.continuousOn
  -- the closed curve: `∫ g' = 0` and `∫ ⟪g, g'⟫ = 0`
  have hd0 : ∫ t in (0 : ℝ)..1, deriv g t = 0 := by
    have := integral_eq_sub_of_pieces hle hgc hder hintp
    rw [h0, h1] at this
    rw [this, hg_def, γ.extend_one, γ.extend_zero, sub_self]
  have hconjInt : IntervalIntegrable (fun t => (starRingEnd ℂ) (deriv g t)) volume 0 1 :=
    intervalIntegrable_clm conjCLE.toContinuousLinearMap hint
  have hcd0 : ∫ t in (0 : ℝ)..1, (starRingEnd ℂ) (deriv g t) = 0 := by
    have := LinearIsometry.intervalIntegral_comp_comm (μ := volume) (a := 0) (b := 1)
      conjLIE.toLinearIsometry (deriv g)
    simp only [LinearIsometryEquiv.coe_toLinearIsometry, conjLIE_apply] at this
    rw [this, hd0, map_zero]
  -- the force
  set A : ℂ := ∫ t in (0 : ℝ)..1, (p (g t) : ℂ) * deriv g t with hA_def
  have hAi : IntervalIntegrable (fun t => (p (g t) : ℂ) * deriv g t) volume 0 1 :=
    hmul _ (continuous_ofReal.comp hpg)
  have hFy : pressureForceY γ p = A.re := by
    rw [pressureForceY, curveIntegral_eq_intervalIntegral_deriv, hA_def, ← reCLM_apply,
      ← reCLM.intervalIntegral_comp_comm hAi]
    simp [hg_def]
  have hFx : pressureForceX γ p = -A.im := by
    rw [pressureForceX, curveIntegral_eq_intervalIntegral_deriv, hA_def, ← imCLM_apply,
      ← imCLM.intervalIntegral_comp_comm hAi, ← intervalIntegral.integral_neg]
    simp [hg_def]
  have hconjA : (starRingEnd ℂ) A =
      ∫ t in (0 : ℝ)..1, (p (g t) : ℂ) * (starRingEnd ℂ) (deriv g t) := by
    have := LinearIsometry.intervalIntegral_comp_comm (μ := volume) (a := 0) (b := 1)
      conjLIE.toLinearIsometry (fun t => (p (g t) : ℂ) * deriv g t)
    simp only [LinearIsometryEquiv.coe_toLinearIsometry, conjLIE_apply, map_mul, conj_ofReal]
      at this
    rw [hA_def, ← this]
  have hpt : EqOn (fun t => (p (g t) : ℂ) * (starRingEnd ℂ) (deriv g t))
      (fun t => (p₀ : ℂ) * (starRingEnd ℂ) (deriv g t) -
        (ρ / 2 : ℂ) * (W (g t) ^ 2 * deriv g t)) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hst := hs t ht
    simp only [hB' (g t) (hcl t)]
    set w := W (g t)
    set v := deriv g t
    simp only [mul_im] at hst
    apply Complex.ext
    · simp only [mul_re, mul_im, sub_re, conj_re, conj_im, ofReal_re, ofReal_im, sq,
        div_ofNat_re, div_ofNat_im, Complex.norm_def, Complex.normSq_apply]
      rw [Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
      linear_combination (-ρ * w.im) * hst
    · simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, sq, sub_im,
        div_ofNat_re, div_ofNat_im, Complex.norm_def, Complex.normSq_apply]
      rw [Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
      linear_combination (ρ * w.re) * hst
  have hW2int : IntervalIntegrable (fun t => W (g t) ^ 2 * deriv g t) volume 0 1 :=
    hmul _ (hWg.pow 2)
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_sub
    (hconjInt.const_mul _) (hW2int.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hcd0, mul_zero, zero_sub] at hconjA
  have hW2 : (∫ᶜ z in γ, (W z ^ 2) • (1 : ℂ →L[ℂ] ℂ)) =
      ∫ t in (0 : ℝ)..1, W (g t) ^ 2 * deriv g t := by
    rw [curveIntegral_eq_intervalIntegral_deriv]
    simp [hg_def]
  refine ⟨?_, ?_⟩
  · rw [hFx, hFy, hW2]
    have key : ((-A.im : ℝ) : ℂ) - I * (A.re : ℂ) = -I * (starRingEnd ℂ) A := by
      apply Complex.ext <;> simp
    rw [key, hconjA]
    ring
  -- the pitching moment
  set B : ℂ := ∫ t in (0 : ℝ)..1, g t * W (g t) ^ 2 * deriv g t with hB_def
  have hBi : IntervalIntegrable (fun t => g t * W (g t) ^ 2 * deriv g t) volume 0 1 :=
    hmul _ (hgc.mul (hWg.pow 2))
  have hzW2 : (∫ᶜ z in γ, (z * W z ^ 2) • (1 : ℂ →L[ℂ] ℂ)) = B := by
    rw [curveIntegral_eq_intervalIntegral_deriv]
    simp [hg_def, hB_def]
  have hM : pitchingMoment γ p =
      ∫ t in (0 : ℝ)..1, p (g t) * ((starRingEnd ℂ) (g t) * deriv g t).re := by
    rw [pitchingMoment, curveIntegral_eq_intervalIntegral_deriv]
    congr 1
    ext t
    simp [hg_def, mul_re]
    ring
  have hQp : ∀ i < k, IntervalIntegrable (fun t => ((starRingEnd ℂ) (g t) * deriv g t).re)
      volume (τ i) (τ (i + 1)) := fun i hi => by
    simpa only [reCLM_apply, Function.comp_apply] using intervalIntegrable_clm reCLM
      ((hintp i hi).continuousOn_mul (continuous_conj.comp hgc).continuousOn)
  have hQ : IntervalIntegrable (fun t => ((starRingEnd ℂ) (g t) * deriv g t).re) volume 0 1 := by
    simpa [h0, h1] using IntervalIntegrable.trans_iterate hQp
  have hQ0 : ∫ t in (0 : ℝ)..1, ((starRingEnd ℂ) (g t) * deriv g t).re = 0 := by
    have := integral_eq_sub_of_pieces (F := fun t => ‖g t‖ ^ 2 / 2) hle
      ((continuous_norm.comp hgc).pow 2 |>.div_const 2) (fun i hi t ht => by
        convert (hder i hi t ht).norm_sq.div_const 2 using 1
        rw [Complex.inner, mul_comm]
        ring) hQp
    rw [h0, h1] at this
    rw [this, hg_def, γ.extend_one, γ.extend_zero, sub_self]
  have hR : IntervalIntegrable (fun t => (-(ρ / 2 : ℂ) * (g t * W (g t) ^ 2 * deriv g t)).re)
      volume 0 1 := by
    simpa only [reCLM_apply] using intervalIntegrable_clm reCLM (hBi.const_mul (-(ρ / 2 : ℂ)))
  have hptM : EqOn (fun t => p (g t) * ((starRingEnd ℂ) (g t) * deriv g t).re)
      (fun t => p₀ * ((starRingEnd ℂ) (g t) * deriv g t).re +
        (-(ρ / 2 : ℂ) * (g t * W (g t) ^ 2 * deriv g t)).re) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hst := hs t ht
    simp only [hB' (g t) (hcl t)]
    set w := W (g t)
    set v := deriv g t
    set z := g t
    simp only [mul_im] at hst
    simp only [mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, ofReal_re, ofReal_im, sq,
      div_ofNat_re, div_ofNat_im, Complex.norm_def, Complex.normSq_apply]
    rw [Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
    linear_combination (-ρ * (w.im * z.re + w.re * z.im)) * hst
  rw [hM, intervalIntegral.integral_congr hptM, intervalIntegral.integral_add (hQ.const_mul _) hR,
    intervalIntegral.integral_const_mul, hQ0, mul_zero, zero_add, hzW2]
  have := reCLM.intervalIntegral_comp_comm (hBi.const_mul (-(ρ / 2 : ℂ)))
  simp only [reCLM_apply] at this
  rw [this, intervalIntegral.integral_const_mul]

end FluidDynamics.IdealAirfoilModels.BlasiusContour
