/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Physlib.SpaceAndTime.Space.Derivatives.Curl

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Exponential magnetic screening in the London model

## i. Overview

For positive `μ₀`, `n` and `m`, nonzero `q` and penetration depth `λ = √(m / (μ₀ n q²))`,
a magnetic profile `b`, continuous and bounded on `[0, ∞)` and twice continuously
differentiable on `(0, ∞)` with surface value `b 0 = B₀`, together with the field
`B p = (0, 0, b (p 0))` on the half-space `p 0 > 0` and a continuously differentiable
current field `J` satisfying Ampère's law `curl B = μ₀ • J` and London's equation
`curl J = -(n q² / m) • B`, must be the decaying exponential `b x = B₀ exp (-x / λ)`
for `x ≥ 0`, with current `J p = (0, B₀ / (μ₀ λ) exp (-(p 0) / λ), 0)` for `p 0 > 0`.

The proof computes both curls componentwise: Ampère's law forces
`J p = (0, -(b′ (p 0)) / μ₀, 0)` on the half-space, and the London equation then gives
the second-order equation `b″ = (μ₀ n q² / m) b` on `(0, ∞)`. Writing the rate as
`k = 1 / λ`, the combination `b′ + k b` satisfies a growing linear equation, so
boundedness forces it to vanish; hence `b′ = -k b`, and continuity at the surface fixes
the remaining constant to `B₀`. The current formula follows from the profile of `J`.
The continuous differentiability of `J` is part of the interface but is not needed,
since `J` is already determined on the half-space by Ampère's law.

## ii. Key results

- `exponential_magnetic_screening` : the London-model profile is `b x = B₀ exp (-x / λ)` for
  `x ≥ 0`, with current `J p = (0, B₀ / (μ₀ λ) exp (-(p 0) / λ), 0)` for `p 0 > 0`.

## iii. Table of contents

- A. Exponential magnetic screening

## iv. References

* R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
  Volume III, New Millennium Edition, online edition, California Institute of Technology,
  Sections 21-5 and 21-6: https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S6.
-/

open Topology Filter

namespace PhyslibExt.CondensedMatter

/-! ## A. Exponential magnetic screening -/

private theorem curl_apply (F : Space → EuclideanSpace ℝ (Fin 3)) (p : Space) (i : Fin 3) :
    Space.curl F p i =
      Space.deriv (i + 1) (fun x => F x (i + 2)) p -
        Space.deriv (i + 2) (fun x => F x (i + 1)) p := rfl

private theorem hasFDerivAt_eval0 (p : Space) :
    HasFDerivAt (fun q : Space => q 0) (Space.coordCLM 0) p := by
  have h : (fun q : Space => q 0) = ⇑(Space.coordCLM 0) := by
    funext q
    simp [Space.coordCLM_apply, Space.coord_apply]
  rw [h]
  exact (Space.coordCLM 0).hasFDerivAt

private theorem deriv_comp_eval0 (g : ℝ → ℝ) (g' : ℝ) (p : Space) (x0 : ℝ)
    (hg : HasDerivAt g g' x0) (hp : p 0 = x0) (μ : Fin 3) :
    Space.deriv μ (fun q : Space => g (q 0)) p = g' * (if μ = 0 then (1 : ℝ) else 0) := by
  have hg' : HasFDerivAt g ((1 : ℝ →L[ℝ] ℝ).smulRight g') (p 0) := by
    rw [hp]; exact hg.hasFDerivAt
  have hc := hg'.comp p (hasFDerivAt_eval0 p)
  have hfd := hc.fderiv
  have hval : fderiv ℝ (fun q : Space => g (q 0)) p (Space.basis μ)
      = g' * (Space.coordCLM 0 (Space.basis μ)) := by
    have hcongr := congrArg (fun F => F (Space.basis μ)) hfd
    simpa [Function.comp_def, mul_comm] using hcongr
  rw [Space.deriv_eq, hval]
  congr 1
  rw [Space.coordCLM_apply, Space.coord_apply, Space.basis_apply]

private theorem eventually_halfspace (p : Space) (hp : 0 < p 0) :
    ∀ᶠ q in 𝓝 p, 0 < q 0 :=
  (Space.eval_continuous 0).continuousAt.eventually (eventually_gt_nhds hp)

private theorem B_comp0_eventually (B : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (p : Space) (hp : 0 < p 0) :
    (fun q => B q 0) =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [eventually_halfspace p hp] with q hq
  rw [hB q hq]
  simp

private theorem B_comp1_eventually (B : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (p : Space) (hp : 0 < p 0) :
    (fun q => B q 1) =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [eventually_halfspace p hp] with q hq
  rw [hB q hq]
  simp

private theorem B_comp2_eventually (B : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (p : Space) (hp : 0 < p 0) :
    (fun q => B q 2) =ᶠ[𝓝 p] (fun q => b (q 0)) := by
  filter_upwards [eventually_halfspace p hp] with q hq
  rw [hB q hq]
  simp

private theorem deriv_B_comp0 (B : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (p : Space) (hp : 0 < p 0) (μ : Fin 3) :
    Space.deriv μ (fun q => B q 0) p = 0 := by
  rw [Space.deriv_eq, (B_comp0_eventually B b hB p hp).fderiv_eq]
  simp

private theorem deriv_B_comp1 (B : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (p : Space) (hp : 0 < p 0) (μ : Fin 3) :
    Space.deriv μ (fun q => B q 1) p = 0 := by
  rw [Space.deriv_eq, (B_comp1_eventually B b hB p hp).fderiv_eq]
  simp

private theorem deriv_B_comp2 (B : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (p : Space) (hp : 0 < p 0)
    (hb : HasDerivAt b (deriv b (p 0)) (p 0)) (μ : Fin 3) :
    Space.deriv μ (fun q => B q 2) p
      = deriv b (p 0) * (if μ = 0 then (1 : ℝ) else 0) := by
  have hcomp := deriv_comp_eval0 b (deriv b (p 0)) p (p 0) hb rfl μ
  rw [Space.deriv_eq] at hcomp ⊢
  rw [(B_comp2_eventually B b hB p hp).fderiv_eq]
  exact hcomp

private theorem curlB_comp0 (B : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (p : Space) (hp : 0 < p 0)
    (hb : HasDerivAt b (deriv b (p 0)) (p 0)) :
    Space.curl B p 0 = 0 := by
  have h0 : Space.curl B p 0 =
      Space.deriv 1 (fun x => B x 2) p - Space.deriv 2 (fun x => B x 1) p := by
    rw [curl_apply]; simp
  rw [h0, deriv_B_comp2 B b hB p hp hb 1, deriv_B_comp1 B b hB p hp 2]
  simp

private theorem curlB_comp1 (B : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (p : Space) (hp : 0 < p 0)
    (hb : HasDerivAt b (deriv b (p 0)) (p 0)) :
    Space.curl B p 1 = -deriv b (p 0) := by
  have h1 : Space.curl B p 1 =
      Space.deriv 2 (fun x => B x 0) p - Space.deriv 0 (fun x => B x 2) p := by
    rw [curl_apply]; simp
  rw [h1, deriv_B_comp0 B b hB p hp 2, deriv_B_comp2 B b hB p hp hb 0]
  simp

private theorem curlB_comp2 (B : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (p : Space) (hp : 0 < p 0) :
    Space.curl B p 2 = 0 := by
  have h2 : Space.curl B p 2 =
      Space.deriv 0 (fun x => B x 1) p - Space.deriv 1 (fun x => B x 0) p := by
    rw [curl_apply]; simp
  rw [h2, deriv_B_comp1 B b hB p hp 0, deriv_B_comp0 B b hB p hp 1]
  simp

private theorem J_comp0 (B J : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (μ₀ : ℝ) (hμ₀ : μ₀ ≠ 0)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (hAmpere : ∀ q : Space, 0 < q 0 → Space.curl B q = μ₀ • J q)
    (p : Space) (hp : 0 < p 0)
    (hb : HasDerivAt b (deriv b (p 0)) (p 0)) :
    J p 0 = 0 := by
  have hA := congrArg (fun v => v 0) (hAmpere p hp)
  simp only [PiLp.smul_apply, smul_eq_mul] at hA
  rw [curlB_comp0 B b hB p hp hb] at hA
  exact (mul_eq_zero.mp hA.symm).resolve_left hμ₀

private theorem J_comp1 (B J : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (μ₀ : ℝ) (hμ₀ : μ₀ ≠ 0)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (hAmpere : ∀ q : Space, 0 < q 0 → Space.curl B q = μ₀ • J q)
    (p : Space) (hp : 0 < p 0)
    (hb : HasDerivAt b (deriv b (p 0)) (p 0)) :
    J p 1 = -(deriv b (p 0)) / μ₀ := by
  have hA := congrArg (fun v => v 1) (hAmpere p hp)
  simp only [PiLp.smul_apply, smul_eq_mul] at hA
  rw [curlB_comp1 B b hB p hp hb] at hA
  rw [eq_div_iff hμ₀]
  linear_combination -hA

private theorem J_comp2 (B J : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (μ₀ : ℝ) (hμ₀ : μ₀ ≠ 0)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (hAmpere : ∀ q : Space, 0 < q 0 → Space.curl B q = μ₀ • J q)
    (p : Space) (hp : 0 < p 0) :
    J p 2 = 0 := by
  have hA := congrArg (fun v => v 2) (hAmpere p hp)
  simp only [PiLp.smul_apply, smul_eq_mul] at hA
  rw [curlB_comp2 B b hB p hp] at hA
  exact (mul_eq_zero.mp hA.symm).resolve_left hμ₀

private theorem J_eq_prof (B J : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (μ₀ : ℝ) (hμ₀ : μ₀ ≠ 0)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (hAmpere : ∀ q : Space, 0 < q 0 → Space.curl B q = μ₀ • J q)
    (hb : ∀ q : Space, 0 < q 0 → HasDerivAt b (deriv b (q 0)) (q 0))
    (q : Space) (hq : 0 < q 0) :
    J q = WithLp.toLp 2 ![0, -(deriv b (q 0)) / μ₀, 0] := by
  ext i
  fin_cases i
  · simp [J_comp0 B J b μ₀ hμ₀ hB hAmpere q hq (hb q hq)]
  · simp [J_comp1 B J b μ₀ hμ₀ hB hAmpere q hq (hb q hq)]
  · simp [J_comp2 B J b μ₀ hμ₀ hB hAmpere q hq]

private theorem hasDerivAt_Jprof (b : ℝ → ℝ) (μ₀ : ℝ) (x0 : ℝ)
    (hdb : HasDerivAt (deriv b) (deriv (deriv b) x0) x0) :
    HasDerivAt (fun x => -(deriv b x) / μ₀) (-(deriv (deriv b) x0) / μ₀) x0 :=
  hdb.neg.div_const μ₀

private theorem curlJ_comp2 (J : Space → EuclideanSpace ℝ (Fin 3)) (b : ℝ → ℝ)
    (μ₀ : ℝ)
    (hJ : ∀ q : Space, 0 < q 0 →
      J q = WithLp.toLp 2 ![0, -(deriv b (q 0)) / μ₀, 0])
    (p : Space) (hp : 0 < p 0)
    (hg : HasDerivAt (fun x => -(deriv b x) / μ₀) (-(deriv (deriv b) (p 0)) / μ₀) (p 0)) :
    Space.curl J p 2 = -(deriv (deriv b) (p 0)) / μ₀ := by
  have h2 : Space.curl J p 2 =
      Space.deriv 0 (fun x => J x 1) p - Space.deriv 1 (fun x => J x 0) p := by
    rw [curl_apply]; simp
  have e0 : (fun q : Space => J q 0) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [eventually_halfspace p hp] with q hq
    rw [hJ q hq]; simp
  have e1 : (fun q : Space => J q 1) =ᶠ[𝓝 p] (fun q => -(deriv b (q 0)) / μ₀) := by
    filter_upwards [eventually_halfspace p hp] with q hq
    rw [hJ q hq]; simp
  have d0 : Space.deriv 1 (fun x => J x 0) p = 0 := by
    rw [Space.deriv_eq, e0.fderiv_eq]; simp
  have d1 : Space.deriv 0 (fun x => J x 1) p = -(deriv (deriv b) (p 0)) / μ₀ := by
    have hcomp := deriv_comp_eval0 _ _ p (p 0) hg rfl 0
    rw [Space.deriv_eq] at hcomp ⊢
    rw [e1.fderiv_eq]
    simpa using hcomp
  rw [h2, d1, d0, sub_zero]

private theorem second_order_ode (B J : Space → EuclideanSpace ℝ (Fin 3))
    (b : ℝ → ℝ) (μ₀ n m q : ℝ) (hμ₀ : μ₀ ≠ 0) (hm : m ≠ 0)
    (hB : ∀ q : Space, 0 < q 0 → B q = WithLp.toLp 2 ![0, 0, b (q 0)])
    (hAmpere : ∀ q : Space, 0 < q 0 → Space.curl B q = μ₀ • J q)
    (hLondon : ∀ r : Space, 0 < r 0 →
      Space.curl J r = -(n * q ^ 2 / m) • B r)
    (hb : ∀ q : Space, 0 < q 0 → HasDerivAt b (deriv b (q 0)) (q 0))
    (hdb : ∀ x0 : ℝ, 0 < x0 → HasDerivAt (deriv b) (deriv (deriv b) x0) x0)
    (x : ℝ) (hx : 0 < x) :
    deriv (deriv b) x = (μ₀ * n * q ^ 2 / m) * b x := by
  let p : Space := ⟨fun _ => x⟩
  have hp0 : p 0 = x := rfl
  have hp : 0 < p 0 := by rw [hp0]; exact hx
  have hJ : ∀ q : Space, 0 < q 0 →
      J q = WithLp.toLp 2 ![0, -(deriv b (q 0)) / μ₀, 0] :=
    J_eq_prof B J b μ₀ hμ₀ hB hAmpere hb
  have hg : HasDerivAt (fun x => -(deriv b x) / μ₀)
      (-(deriv (deriv b) (p 0)) / μ₀) (p 0) :=
    hasDerivAt_Jprof b μ₀ (p 0) (by rw [hp0]; exact hdb x hx)
  have hL := congrArg (fun v => v 2) (hLondon p hp)
  simp only [PiLp.smul_apply, smul_eq_mul] at hL
  rw [curlJ_comp2 J b μ₀ hJ p hp hg] at hL
  have hB2 : B p 2 = b x := by rw [hB p hp]; simp [hp0]
  rw [hB2, hp0] at hL
  field_simp at hL ⊢
  linarith

private theorem linear_ode (c : ℝ) (w : ℝ → ℝ)
    (hw : DifferentiableOn ℝ w (Set.Ioi 0))
    (hode : ∀ x ∈ Set.Ioi 0, deriv w x = c * w x) :
    ∀ x ∈ Set.Ioi 0, w x = w 1 * Real.exp (c * (x - 1)) := by
  have hexp : Differentiable ℝ (fun x => Real.exp (-(c * x))) :=
    Real.differentiable_exp.comp (by fun_prop)
  have hh : DifferentiableOn ℝ (fun x => w x * Real.exp (-(c * x))) (Set.Ioi 0) :=
    hw.mul hexp.differentiableOn
  have hderiv : ∀ x ∈ Set.Ioi 0, deriv (fun x => w x * Real.exp (-(c * x))) x = 0 := by
    intro x hx
    have hwx : DifferentiableAt ℝ w x := hw.differentiableAt (isOpen_Ioi.mem_nhds hx)
    have hE : DifferentiableAt ℝ (fun x => Real.exp (-(c * x))) x := hexp x
    have hinner : deriv (fun x : ℝ => -(c * x)) x = -c := by
      have hfun : (fun x : ℝ => -(c * x)) = fun x => (-c) * x := by funext y; ring
      rw [hfun, deriv_const_mul_id]
    have hEderiv : deriv (fun x => Real.exp (-(c * x))) x
        = Real.exp (-(c * x)) * (-c) := by
      rw [deriv_exp (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => -(c * x)) x)]
      rw [hinner]
    rw [deriv_fun_mul hwx hE, hode x hx, hEderiv]
    ring
  have hconst : ∀ x ∈ Set.Ioi 0, w x * Real.exp (-(c * x))
      = w 1 * Real.exp (-(c * 1)) := fun x hx =>
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected hh
      (fun y hy => hderiv y hy)
      hx (by simp)
  intro x hx
  have hcon := hconst x hx
  have hcancel : Real.exp (-(c * x)) * Real.exp (c * x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul := congrArg (fun t => t * Real.exp (c * x)) hcon
  rw [mul_assoc, hcancel, mul_one] at hmul
  have hexp_eq : Real.exp (-(c * 1)) * Real.exp (c * x) = Real.exp (c * (x - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hmul, mul_assoc, hexp_eq]

private theorem exp_growing_coeff_eq_zero (c : ℝ) (hc : 0 < c) (w : ℝ → ℝ)
    (hw : ∀ x ∈ Set.Ioi 0, w x = w 1 * Real.exp (c * (x - 1)))
    (M : ℝ) (hM : ∀ x ∈ Set.Ioi 0, |w x| ≤ M) : w 1 = 0 := by
  by_contra hC
  have h1 : Tendsto (fun x : ℝ => x - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_id
  have hinner : Tendsto (fun x : ℝ => c * (x - 1)) atTop atTop := h1.const_mul_atTop hc
  have hexp : Tendsto (fun x : ℝ => Real.exp (c * (x - 1))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hinner
  have hlim : Tendsto (fun x : ℝ => |w 1| * Real.exp (c * (x - 1))) atTop atTop :=
    hexp.const_mul_atTop (abs_pos.mpr hC)
  obtain ⟨x, hx0, hxM⟩ :=
    ((eventually_gt_atTop 0).and (hlim.eventually (eventually_gt_atTop M))).exists
  have hle := hM x hx0
  rw [hw x hx0, abs_mul, abs_of_nonneg (Real.exp_nonneg _)] at hle
  linarith

/-- In the London model, let `μ₀, n, m > 0`, `q ≠ 0`, and let the penetration depth be
`λ = √(m / (μ₀ n q²))`. A real profile `b`, continuous and bounded on `[0, ∞)` and twice
continuously differentiable on `(0, ∞)`, has surface value `b 0 = B₀`, for arbitrary real `B₀`.
On the open half-space `p 0 > 0`, let `B p = (0, 0, b (p 0))`, and let `J` be a continuously
differentiable spatial current field. If Ampère's law without displacement current gives
`curl B = μ₀ • J` and the London model assumption gives `curl J = -(n q² / m) • B`, then
`b x = B₀ exp (-x / λ)` for every `x ≥ 0`, and
`J p = (0, B₀ / (μ₀ λ) exp (-(p 0) / λ), 0)` whenever `p 0 > 0`.

The functions are extended to all real or spatial arguments, with hypotheses imposed only on
the stated domains. No differentiability or current formula is required at the surface,
and no separate `C¹`
assumption on `J` is needed beyond `hb_smooth` and the two curl equations.
London's equation is a hypothesis of the model; boundedness excludes the growing exponential.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
New Millennium Edition, online edition, California Institute of Technology, Sections 21-5 and 21-6:
https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S6. -/
public theorem exponential_magnetic_screening
    (μ₀ n m q B₀ lambda : ℝ) (hμ₀ : 0 < μ₀) (hn : 0 < n) (hm : 0 < m) (hq : q ≠ 0)
    (hLambda : lambda = Real.sqrt (m / (μ₀ * n * q ^ 2)))
    (b : ℝ → ℝ) (hb_continuous : ContinuousOn b (Set.Ici 0))
    (hb_smooth : ContDiffOn ℝ 2 b (Set.Ioi 0))
    (hb_bounded : Bornology.IsBounded (b '' Set.Ici 0)) (hb_surface : b 0 = B₀)
    (B J : Space → EuclideanSpace ℝ (Fin 3))
    (hB : ∀ p : Space, 0 < p 0 → B p = WithLp.toLp 2 ![0, 0, b (p 0)])
    (hAmpere : ∀ p : Space, 0 < p 0 → Space.curl B p = μ₀ • J p)
    (hLondon : ∀ p : Space, 0 < p 0 →
      Space.curl J p = -(n * q ^ 2 / m) • B p) :
    (∀ x : ℝ, 0 ≤ x → b x = B₀ * Real.exp (-x / lambda)) ∧
      ∀ p : Space, 0 < p 0 →
        J p = WithLp.toLp 2 ![0, B₀ / (μ₀ * lambda) * Real.exp (-(p 0) / lambda), 0] := by
  have hμ₀' : μ₀ ≠ 0 := ne_of_gt hμ₀
  have hm' : m ≠ 0 := ne_of_gt hm
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  have hinner : 0 < m / (μ₀ * n * q ^ 2) :=
    div_pos hm (mul_pos (mul_pos hμ₀ hn) hq2)
  have hlam_pos : 0 < lambda := by rw [hLambda]; exact Real.sqrt_pos.mpr hinner
  have hlam_ne : lambda ≠ 0 := ne_of_gt hlam_pos
  have hlam_sq : lambda ^ 2 = m / (μ₀ * n * q ^ 2) := by
    rw [hLambda, Real.sq_sqrt hinner.le]
  set k : ℝ := lambda⁻¹ with hk_def
  have hk_pos : 0 < k := by rw [hk_def]; exact inv_pos.mpr hlam_pos
  have hk2 : k ^ 2 = μ₀ * n * q ^ 2 / m := by
    rw [hk_def, inv_pow, hlam_sq, inv_div]
  have hdiff1 : DifferentiableOn ℝ b (Set.Ioi 0) := hb_smooth.differentiableOn (by decide)
  have hdb1 : DifferentiableOn ℝ (deriv b) (Set.Ioi 0) :=
    (hb_smooth.deriv_of_isOpen (m := 1) isOpen_Ioi (by decide)).differentiableOn one_ne_zero
  have hb_at : ∀ q : Space, 0 < q 0 → HasDerivAt b (deriv b (q 0)) (q 0) :=
    fun q hq => (hdiff1.differentiableAt (isOpen_Ioi.mem_nhds hq)).hasDerivAt
  have hdb_at : ∀ x0 : ℝ, 0 < x0 → HasDerivAt (deriv b) (deriv (deriv b) x0) x0 :=
    fun x0 hx0 => (hdb1.differentiableAt (isOpen_Ioi.mem_nhds hx0)).hasDerivAt
  have hODE : ∀ x ∈ Set.Ioi 0, deriv (deriv b) x = k ^ 2 * b x := by
    intro x hx
    have h := second_order_ode B J b μ₀ n m q hμ₀' hm' hB hAmpere hLondon
      hb_at hdb_at x hx
    rwa [← hk2] at h
  set w : ℝ → ℝ := deriv b - fun x => k * b x with hw_def
  have hw_diff : DifferentiableOn ℝ w (Set.Ioi 0) := hdb1.sub (hdiff1.const_mul k)
  have hw_ode : ∀ x ∈ Set.Ioi 0, deriv w x = (-k) * w x := by
    intro x hx
    have hxI := isOpen_Ioi.mem_nhds hx
    have e : deriv w x = deriv (deriv b) x - k * deriv b x := by
      rw [hw_def, deriv_sub (hdb1.differentiableAt hxI)
        ((hdiff1.const_mul k).differentiableAt hxI), deriv_const_mul_field]
    rw [e, hODE x hx, hw_def]
    simp only [Pi.sub_apply]
    ring
  have hw_form := linear_ode (-k) w hw_diff hw_ode
  obtain ⟨M, hM⟩ := hb_bounded.exists_norm_le
  have hb_bound : ∀ x ∈ Set.Ioi 0, |b x| ≤ M := by
    intro x hx
    have hmem : b x ∈ b '' Set.Ici 0 := ⟨x, le_of_lt hx, rfl⟩
    have hle := hM (b x) hmem
    rwa [Real.norm_eq_abs] at hle
  have hexp_le : ∀ x ∈ Set.Ioi 0, Real.exp (-k * (x - 1)) ≤ Real.exp k := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have hkx : 0 ≤ k * x := mul_nonneg hk_pos.le (le_of_lt hx)
    linarith
  have hw_bound : ∀ x ∈ Set.Ioi 0, |w x| ≤ |w 1| * Real.exp k := by
    intro x hx
    rw [hw_form x hx, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hexp_le x hx) (abs_nonneg _)
  have hdb_bound : ∀ x ∈ Set.Ioi 0, |deriv b x| ≤ |w 1| * Real.exp k + k * M := by
    intro x hx
    have e : deriv b x = w x + k * b x := by
      rw [hw_def]; simp only [Pi.sub_apply]; ring
    rw [e]
    calc |w x + k * b x| ≤ |w x| + |k * b x| := abs_add_le _ _
      _ ≤ |w 1| * Real.exp k + k * M := by
          have h1 := hw_bound x hx
          have h2 : |k * b x| ≤ k * M := by
            rw [abs_mul, abs_of_nonneg hk_pos.le]
            exact mul_le_mul_of_nonneg_left (hb_bound x hx) hk_pos.le
          linarith
  set v : ℝ → ℝ := deriv b + fun x => k * b x with hv_def
  have hv_diff : DifferentiableOn ℝ v (Set.Ioi 0) := hdb1.add (hdiff1.const_mul k)
  have hv_ode : ∀ x ∈ Set.Ioi 0, deriv v x = k * v x := by
    intro x hx
    have hxI := isOpen_Ioi.mem_nhds hx
    have e : deriv v x = deriv (deriv b) x + k * deriv b x := by
      rw [hv_def, deriv_add (hdb1.differentiableAt hxI)
        ((hdiff1.const_mul k).differentiableAt hxI), deriv_const_mul_field]
    rw [e, hODE x hx, hv_def]
    simp only [Pi.add_apply]
    ring
  have hv_form := linear_ode k v hv_diff hv_ode
  have hv_bound : ∀ x ∈ Set.Ioi 0, |v x| ≤ (|w 1| * Real.exp k + k * M) + k * M := by
    intro x hx
    have e : v x = deriv b x + k * b x := by
      rw [hv_def]; simp only [Pi.add_apply]
    rw [e]
    calc |deriv b x + k * b x| ≤ |deriv b x| + |k * b x| := abs_add_le _ _
      _ ≤ (|w 1| * Real.exp k + k * M) + k * M := by
          have h1 := hdb_bound x hx
          have h2 : |k * b x| ≤ k * M := by
            rw [abs_mul, abs_of_nonneg hk_pos.le]
            exact mul_le_mul_of_nonneg_left (hb_bound x hx) hk_pos.le
          linarith
  have hv1 : v 1 = 0 := exp_growing_coeff_eq_zero k hk_pos v hv_form _ hv_bound
  have hv_zero : ∀ x ∈ Set.Ioi 0, v x = 0 := by
    intro x hx
    rw [hv_form x hx, hv1, zero_mul]
  have hderiv_neg : ∀ x ∈ Set.Ioi 0, deriv b x = -k * b x := by
    intro x hx
    have h0 := hv_zero x hx
    rw [hv_def] at h0
    simp only [Pi.add_apply] at h0
    linarith
  have hb_form := linear_ode (-k) b hdiff1 hderiv_neg
  have hcont0 : ContinuousWithinAt b (Set.Ioi 0) 0 :=
    (hb_continuous.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
  have hform_cont : Continuous (fun x : ℝ => b 1 * Real.exp (-k * (x - 1))) := by
    fun_prop
  have hT2 : Filter.Tendsto (fun x => b 1 * Real.exp (-k * (x - 1)))
      (𝓝[Set.Ioi 0] 0) (𝓝 (b 1 * Real.exp (-k * (0 - 1)))) :=
    hform_cont.continuousAt.continuousWithinAt
  have heq : b =ᶠ[𝓝[Set.Ioi 0] 0] (fun x => b 1 * Real.exp (-k * (x - 1))) :=
    Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun x hx => hb_form x hx)
  have hT1 : Filter.Tendsto b (𝓝[Set.Ioi 0] 0) (𝓝 (b 0)) := hcont0
  have hT1' : Filter.Tendsto b (𝓝[Set.Ioi 0] 0)
      (𝓝 (b 1 * Real.exp (-k * (0 - 1)))) := Filter.Tendsto.congr' heq.symm hT2
  have hlim : b 1 * Real.exp (-k * (0 - 1)) = B₀ := by
    have huniq := tendsto_nhds_unique hT1' hT1
    rwa [hb_surface] at huniq
  have e0 : -k * (0 - 1) = k := by ring
  rw [e0] at hlim
  have hb1 : b 1 = B₀ * Real.exp (-k) := by
    have he : Real.exp k ≠ 0 := Real.exp_ne_zero k
    have h2 : b 1 = B₀ / Real.exp k := by rw [eq_div_iff he]; exact hlim
    rw [h2, div_eq_mul_inv, ← Real.exp_neg]
  have hexp_arg : ∀ x : ℝ, -k + -k * (x - 1) = -x / lambda := by
    intro x
    rw [hk_def, div_eq_mul_inv]
    ring
  have hb_final : ∀ x : ℝ, 0 ≤ x → b x = B₀ * Real.exp (-x / lambda) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx'
    · rw [hb_surface]
      simp
    · have hbx := hb_form x hx'
      rw [hb1] at hbx
      have hexp : Real.exp (-k) * Real.exp (-k * (x - 1)) = Real.exp (-x / lambda) := by
        rw [← Real.exp_add, hexp_arg x]
      calc b x = B₀ * Real.exp (-k) * Real.exp (-k * (x - 1)) := hbx
        _ = B₀ * (Real.exp (-k) * Real.exp (-k * (x - 1))) := by ring
        _ = B₀ * Real.exp (-x / lambda) := by rw [hexp]
  have hJ_final : ∀ p : Space, 0 < p 0 →
      J p = WithLp.toLp 2 ![0, B₀ / (μ₀ * lambda) * Real.exp (-(p 0) / lambda), 0] := by
    intro p hp
    have hJp := J_eq_prof B J b μ₀ hμ₀' hB hAmpere hb_at p hp
    have hd := hderiv_neg (p 0) hp
    have hbf := hb_final (p 0) (le_of_lt hp)
    have hμlam : μ₀ * lambda ≠ 0 := mul_ne_zero hμ₀' hlam_ne
    have hXY : -(deriv b (p 0)) / μ₀
        = B₀ / (μ₀ * lambda) * Real.exp (-(p 0) / lambda) := by
      rw [hd, hbf, hk_def]
      field_simp
    rw [hJp, hXY]
  exact ⟨hb_final, hJ_final⟩

end PhyslibExt.CondensedMatter
