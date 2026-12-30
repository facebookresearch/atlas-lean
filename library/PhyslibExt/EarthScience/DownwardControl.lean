/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Downward control of steady residual upwelling

Wave forcing above a given height determines the residual vertical velocity at that height.

## i. Overview

In the steady spherical quasi-geostrophic model, `x` is latitude and `z` is log-pressure
height increasing upward. The residual velocities `V` northward and `W` upward are zonal
means. The zonal acceleration `G` comes from waves, without additional mean drag. The
momentum balance neglects advection of relative angular momentum compared with the planetary
contribution. The integral follows a column at fixed latitude, not a curved path.

## ii. Key results

* `DownwardControl.weights` specifies absolute convergence and local uniform convergence.
* `DownwardControl.diagnosis` gives the signed vertical velocity from the forcing integral.

## iii. Table of contents

* A. Density and weighted forcing
* B. Latitude derivative of the forcing integral
* C. The steady balances

## iv. References

The two references for the model appear under `DownwardControl.diagnosis`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Filter Topology

namespace DownwardControl

/-! ## A. Density and weighted forcing -/

/-- Density weight at log-pressure height `z` for scale height `H`. -/
def density (H z : ℝ) : ℝ := exp (-z / H)

/-- Signed Coriolis parameter at latitude `x` for angular speed `Ω`. -/
def coriolis (Ω x : ℝ) : ℝ := 2 * Ω * sin x

/-- Weighted integral from height `z` to a finite upper level `b` at latitude `x`. -/
def partialSum (H z : ℝ) (G : ℝ → ℝ → ℝ) (b x : ℝ) : ℝ :=
  ∫ s in z..b, density H s * G x s

/-- Weighted integral above `z` at fixed latitude `x`, with Lebesgue measure in height. -/
def tail (H z : ℝ) (G : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Ioi z, density H s * G x s

/-- Latitude derivative at fixed height. -/
private abbrev dx (G : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ := deriv (fun y => G y z) x

/-- At level `z`, the weighted integrand is absolutely integrable above `z` at each latitude
in `I`. The finite integrals converge to the full integral uniformly on every closed latitude
interval contained in `I`, including singleton intervals. -/
def weights (I : Set ℝ) (H z : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ I, IntegrableOn (fun s => density H s * G x s) (Ioi z)) ∧
  ∀ l u : ℝ, l ≤ u → Icc l u ⊆ I →
    TendstoUniformlyOn (partialSum H z G) (tail H z G) atTop (Icc l u)

/-! ## B. Latitude derivative of the forcing integral -/

variable {I : Set ℝ} {H z z₀ : ℝ} {G : ℝ → ℝ → ℝ}

/-- The density is independent of latitude, so only the forcing is differentiated. -/
private lemma partialD (op : IsOpen I) (hz : z₀ < z)
    (cg : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ioi z₀)) (b : ℝ) (hb : z ≤ b)
    (x : ℝ) (hx : x ∈ I) : HasDerivAt (partialSum H z G b) (partialSum H z (dx G) b x) x := by
  let F (y s : ℝ) := density H s * G y s
  have sub : I ×ˢ uIcc z b ⊆ I ×ˢ Ioi z₀ := by
    rw [uIcc_of_le hb]
    exact fun _ h => ⟨h.1, hz.trans_le h.2.1⟩
  have hf : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ uIcc z b) :=
    (show ContDiffOn ℝ 1 (fun p : ℝ × ℝ => exp (-p.2 / H)) _ by fun_prop).mul (cg.mono sub)
  have hc : ContinuousOn (fun s => fderiv ℝ (fun y => F y s) x) (uIcc z b) :=
    (hf.fderiv_left (f := F) op (n := 0)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨hx, hs⟩)
  have hd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F)
    (op.mem_nhds hx) hf).hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable 1] at hd
  apply hd.congr_deriv
  exact intervalIntegral.integral_congr fun s _ => deriv_const_mul_field (density H s)

/-- On an open latitude interval, uniform convergence on closed subintervals allows passage
from the finite derivatives to the derivative of the full tail. -/
private lemma exchange (op : IsOpen I) (hz : z₀ < z)
    (cg : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ioi z₀))
    (w : weights I H z G) (u : weights I H z (dx G)) (x : ℝ) (hx : x ∈ I) :
    HasDerivAt (tail H z G) (tail H z (dx G) x) x := by
  obtain ⟨l, r, hlr, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds (op.mem_nhds hx)
  have hle := hlr.1.trans hlr.2
  refine hasDerivAt_of_tendstoUniformlyOn (f := partialSum H z G) isOpen_Ioo
    ((u.2 l r hle hs).mono Ioo_subset_Icc_self) ?_ ?_ (Icc_mem_nhds_iff.mp hn)
  · filter_upwards [eventually_ge_atTop z] with b hb y hy
    exact partialD op hz cg b hb y (hs (Ioo_subset_Icc_self hy))
  · exact fun y hy => (w.2 l r hle hs).tendsto_at (Ioo_subset_Icc_self hy)

/-! ## C. The steady balances -/

private lemma latitude {Ω x : ℝ} (hΩ : 0 < Ω)
    (hemi : I ⊆ Ioo 0 (π / 2) ∨ I ⊆ Ioo (-(π / 2)) 0) (hx : x ∈ I) :
    0 < cos x ∧ coriolis Ω x ≠ 0 := by
  have half := half_lt_self pi_pos
  have h : x ∈ Ioo (-(π / 2)) (π / 2) ∧ sin x ≠ 0 := by
    rcases hemi with hn | hs
    · obtain ⟨l, u⟩ := hn hx
      exact ⟨⟨(neg_lt_zero.mpr pi_div_two_pos).trans l, u⟩,
        (sin_pos_of_pos_of_lt_pi l (u.trans half)).ne'⟩
    · obtain ⟨l, u⟩ := hs hx
      exact ⟨⟨l, u.trans pi_div_two_pos⟩, (sin_neg_of_neg_of_neg_pi_lt u
        ((neg_lt_neg half).trans l)).ne⟩
  exact ⟨cos_pos_of_mem_Ioo h.1, mul_ne_zero (mul_pos zero_lt_two hΩ).ne' h.2⟩

/-- **Downward control of steady residual upwelling.** Let `I` be an open latitude interval
contained in one of `(0, π/2)` and `(−π/2, 0)`. Take positive planetary radius `a`, angular
speed `Ω`, and scale height `H`. Write `f(x) = 2Ω sin x` and `r(z) = exp(−z/H)`. The zonal
wave acceleration `G` and the northward and upward residual velocities `V, W` are jointly
`C¹` on `I × (z₀, ∞)`. Assume `−f V = G`, mass continuity
`∂x(V cos x)/(a cos x) + ∂z(r W)/r = 0`, and `r W → 0` at infinite height at each latitude.

Above each level `z > z₀`, the height integrals of `r G` and `r ∂xG` converge absolutely,
with convergence uniform on each closed subinterval of `I`. Then `W(x,z)` equals the negative
latitude derivative of the entire product `(cos x / f(x)) ∫_z^∞ r(s) G(x,s) ds`, divided by
`a r(z) cos x`. The interval condition and positive scale height specify the physical setting.
The argument is local in latitude and uses positivity and smoothness of the density rather
than the sign of `H`. The momentum equation supplies `V` locally, so its separate regularity
is not needed for the identity.

Source: P. H. Haynes, C. J. Marks, M. E. McIntyre, T. G. Shepherd and K. P. Shine, On the
“Downward Control” of Extratropical Diabatic Circulations by Eddy-Induced Mean Zonal Forces,
J. Atmos. Sci. 48 (1991), §2, pp. 654–655, (2.1)–(2.7), in particular the fixed-latitude case
(2.7) rather than the curved paths of (2.6) (not read; unverified).

Source: P. Haynes, Stratospheric Dynamics, Annu. Rev. Fluid Mech. 37 (2005), §3.1, pp. 274–276,
(3.1)–(3.4) and the steady limit discussed before (3.6) (not read; unverified). -/
theorem diagnosis (op : IsOpen I) (_lat : I.OrdConnected)
    (hemi : I ⊆ Ioo 0 (π / 2) ∨ I ⊆ Ioo (-(π / 2)) 0)
    (a Ω : ℝ) (ha : 0 < a) (hΩ : 0 < Ω) (_hH : 0 < H) (V W : ℝ → ℝ → ℝ)
    (cg : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ioi z₀))
    (_cv : ContDiffOn ℝ 1 (Function.uncurry V) (I ×ˢ Ioi z₀))
    (cw : ContDiffOn ℝ 1 (Function.uncurry W) (I ×ˢ Ioi z₀))
    (mom : ∀ x ∈ I, ∀ s > z₀, -coriolis Ω x * V x s = G x s)
    (mass : ∀ x ∈ I, ∀ s > z₀, deriv (fun y => V y s * cos y) x / (a * cos x) +
      deriv (fun v => density H v * W x v) s / density H s = 0)
    (top : ∀ x ∈ I, Tendsto (fun s => density H s * W x s) atTop (𝓝 0))
    (abs : ∀ s > z₀, weights I H s G ∧ weights I H s (fun x z => deriv (fun y => G y z) x))
    (x : ℝ) (hx : x ∈ I) (hz : z₀ < z) :
    W x z = -1 / (a * density H z * cos x) *
      deriv (fun y => cos y / coriolis Ω y * tail H z G y) x := by
  have cp := (latitude hΩ hemi hx).1
  have cf (y : ℝ) (hy : y ∈ I) := (latitude hΩ hemi hy).2
  have den (s : ℝ) : 0 < density H s := exp_pos _
  let b (y : ℝ) := cos y / coriolis Ω y
  have db : DifferentiableAt ℝ b x := differentiableAt_cos.div
    (show DifferentiableAt ℝ (coriolis Ω) x by unfold coriolis; fun_prop) (cf x hx)
  let B := deriv b x
  have hb : HasDerivAt b B x := db.hasDerivAt
  obtain ⟨wg, wd⟩ := abs z hz
  have ex := exchange op hz cg wg wd x hx
  let U (s : ℝ) := density H s * W x s
  let v (s : ℝ) := (B * (density H s * G x s) + b x * (density H s * dx G x s)) / (a * cos x)
  have ig := (wg.1 x hx).const_mul B
  have idg := (wd.1 x hx).const_mul (b x)
  have int : IntegrableOn v (Ioi z) := (ig.add idg).div_const _
  have hd (s : ℝ) (hs : s ∈ Ici z) : HasDerivAt U (v s) s := by
    have hi := hz.trans_le (show z ≤ s from hs)
    have hn := (op.prod isOpen_Ioi).mem_nhds (show (x, s) ∈ I ×ˢ Ioi z₀ from ⟨hx, hi⟩)
    have dg : DifferentiableAt ℝ (fun y => G y s) x :=
      (cg.differentiableOn_one.differentiableAt hn).comp (f := fun y => (y, s)) x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s).differentiableAt
    have dw : DifferentiableAt ℝ (W x) s :=
      (cw.differentiableOn_one.differentiableAt hn).comp (f := fun t => (x, t)) s
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) x s).differentiableAt
    have du : DifferentiableAt ℝ U s :=
      (show DifferentiableAt ℝ (density H) s by unfold density; fun_prop).mul dw
    have eq : (fun y => V y s * cos y) =ᶠ[𝓝 x] fun y => -(b y * G y s) := by
      filter_upwards [op.mem_nhds hx] with y hy
      rw [← mom y hy s hi]
      unfold b
      field_simp [cf y hy]
    have e := mass x hx s hi
    rw [eq.deriv_eq, (hb.fun_mul dg.hasDerivAt).fun_neg.deriv] at e
    change _ + deriv U s / density H s = 0 at e
    apply du.hasDerivAt.congr_deriv
    unfold v dx
    have nz := (den s).ne'
    field_simp at e ⊢
    linarith
  have full := integral_Ioi_of_hasDerivAt_of_tendsto' hd int (top x hx)
  rw [(hb.fun_mul ex).deriv]
  have e : (∫ s in Ioi z, v s) = (B * tail H z G x + b x * tail H z (dx G) x) / (a * cos x) := by
    unfold v tail
    rw [integral_div, integral_add ig idg, integral_const_mul, integral_const_mul]
  rw [e] at full
  have nz := (den z).ne'
  unfold U at full
  field_simp at full ⊢
  linarith

end DownwardControl
