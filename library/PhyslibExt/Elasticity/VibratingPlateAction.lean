/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.Hessian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The two curvature terms in the action of a vibrating plate

## i. Overview

A transverse displacement `u x t` of a plate, with `x` in a planar region `Ω` (points of the
plane are `Fin 2 → ℝ`) and `t` in a time interval `I`, has the unit-mass action

`S[u] = ½ ∫_I ∫_Ω (u_t² - α ∑_{i,j} u_{x_i x_j}² - β (Δu)² + 2 f u) dx dt`

(`action`, with integrand `actionDensity`) for constant bending coefficients `α`, `β` and a load
`f`. The bending energy has two curvature terms: the sum of the squared entries of the spatial
Hessian matrix `MetaMathlibExt.hessianMatrix`, taken over ordered pairs `(i, j)` so that both
mixed entries count, and the square of the Laplacian `Δu`, the trace of that matrix. Derivatives
that do not exist are `0`, as for `deriv` and `hessianMatrix`, and an integral of a non-integrable
function is `0`.

`plate_equation_of_stationary_action`: if `u` is smooth on the space-time interior of `Ω × I`,
`f` is continuous there, the integrand of `S[u]` is integrable on `Ω × I`, and `S` is stationary
at `u` under smooth variations with compact support in the interior, then
`u_tt + (α + β) Δ²u = f` in the interior, with `Δ²u = Δ(Δu)`. The interior equation sees only
the sum `α + β`; boundary conditions are not treated here. The sets `Ω` and `I` are arbitrary:
nothing in the statement or the proof uses that `Ω` is a bounded region or that `I` is a finite
interval, and the integrability of the action density stands for the finiteness of `S[u]`.

The proof writes the derivative of `ε ↦ S[u + ε φ]` at `0` as an integral over space-time, the
action of `u + ε φ` being a quadratic polynomial in `ε`. It integrates by parts once in time and
twice in space, against the compactly supported variation, with Mathlib's
`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`. Symmetry of second derivatives turns the
Hessian term `∑_{i,j} ∂_j ∂_i ∂_i ∂_j u` into the bi-Laplacian, like the Laplacian term. The
fundamental lemma of the calculus of variations,
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, and continuity then give the equation at
every point of the interior.

Model inputs: a scalar transverse displacement, constant coefficients, unit mass density.
Non-goals: boundary conditions, existence of stationary displacements, and any empirical adequacy
claim.

## ii. Key results

- `actionDensity`, `action`: the integrand of the action and the action.
- `plate_equation_of_stationary_action`: stationarity of the action implies the plate equation
  in the space-time interior.

The examples are in `PhyslibExtTest.Elasticity.VibratingPlateActionTest`.

## iii. Table of contents

- A. The action of a vibrating plate
- B. Derivatives of slices
- C. Calculus on an open set of space-time
- D. The first variation of the action
- E. The plate equation

## iv. References

- [V. Ivrii, *Partial Differential Equations* (§10.5.2, Example 10.5.6, action (10.5.35),
  equation (10.5.36) and the boundary-condition observation after (10.5.37), p. 322; §10.4.5,
  (10.4.31), p. 316) (not read; unverified)][ivrii2021pde]
-/

@[expose] public section

open MeasureTheory MetaMathlibExt Filter Topology Set
open scoped ContDiff

namespace Elasticity.VibratingPlate

local notation "X" => (Fin 2 → ℝ) × ℝ
local notation "sp " i => ((Pi.single i (1 : ℝ), (0 : ℝ)) : X)
local notation "tm" => (((0 : Fin 2 → ℝ), (1 : ℝ)) : X)
local notation "Lap " W:max =>
  (fun p : X => ∑ i : Fin 2, fderiv ℝ (fun q => fderiv ℝ W q (sp i)) p (sp i))

local instance : (volume : Measure X).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

/-! ## A. The action of a vibrating plate -/

/-- **Action density of a vibrating plate.** For $\alpha, \beta \in \mathbb{R}$ and
$f, u : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}$, written $f(x, t)$ and $u(x, t)$, the
action density at $(x, t)$ is
$u_t^2 - \alpha \sum_{i,j=1}^2 u_{x_i x_j}^2 - \beta (\Delta u)^2 + 2 f u$, evaluated at
$(x, t)$, where $u_t$ is the derivative of $s \mapsto u(x, s)$ at $t$, $(u_{x_i x_j})$ is the
Hessian matrix of $y \mapsto u(y, t)$ at $x$, $\Delta u$ is its trace, the sum runs over ordered
pairs $(i, j)$, and a derivative that does not exist is taken to be $0$.

Source: [V. Ivrii, *Partial Differential Equations* (§10.5.2, Example 10.5.6, (10.5.35), p. 322)
(not read; unverified)][ivrii2021pde]. -/
noncomputable def actionDensity (α β : ℝ) (f u : (Fin 2 → ℝ) → ℝ → ℝ) (x : Fin 2 → ℝ)
    (t : ℝ) : ℝ :=
  deriv (fun s => u x s) t ^ 2 - α * ∑ i, ∑ j, hessianMatrix (fun y => u y t) x i j ^ 2
    - β * (hessianMatrix (fun y => u y t) x).trace ^ 2 + 2 * f x t * u x t

/-- **Action of a vibrating plate.** For $\alpha, \beta \in \mathbb{R}$,
$f, u : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}$ and sets $\Omega \subseteq \mathbb{R}^2$
and $I \subseteq \mathbb{R}$, the action of $u$ is
$S[u] = \frac12 \int_I \int_\Omega L(x, t)\,dx\,dt$, where $L$ is the action density of $u$ for
$\alpha$, $\beta$ and $f$, the integrals are Lebesgue integrals, and the integral of a
non-integrable function is taken to be $0$.

Source: [V. Ivrii, *Partial Differential Equations* (§10.5.2, Example 10.5.6, (10.5.35), p. 322)
(not read; unverified)][ivrii2021pde]. -/
noncomputable def action (α β : ℝ) (f : (Fin 2 → ℝ) → ℝ → ℝ) (Ω : Set (Fin 2 → ℝ))
    (I : Set ℝ) (u : (Fin 2 → ℝ) → ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ t in I, ∫ x in Ω, actionDensity α β f u x t

/-! ## B. Derivatives of slices -/

-- the time derivative of a slice of a function differentiable at `(x, t)`
private lemma deriv_slice_time {W : X → ℝ} {x : Fin 2 → ℝ} {t : ℝ}
    (hW : DifferentiableAt ℝ W (x, t)) :
    deriv (fun s => W (x, s)) t = fderiv ℝ W (x, t) (0, 1) := by
  have hline : HasDerivAt (fun s : ℝ => ((x, s) : X)) ((0, 1) : X) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hW.hasFDerivAt.comp_hasDerivAt t hline).deriv

-- the spatial derivative of a slice of a function differentiable at `(y, t)`
private lemma fderiv_slice_space {W : X → ℝ} {y : Fin 2 → ℝ} {t : ℝ}
    (hW : DifferentiableAt ℝ W (y, t)) (v : Fin 2 → ℝ) :
    fderiv ℝ (fun z => W (z, t)) y v = fderiv ℝ W (y, t) (v, 0) := by
  have hline : HasFDerivAt (fun z : Fin 2 → ℝ => ((z, t) : X))
      (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
  have h := (hW.hasFDerivAt.comp y hline).fderiv
  rw [show (fun z => W (z, t)) = W ∘ (fun z : Fin 2 → ℝ => ((z, t) : X)) from rfl, h]
  rfl

-- the Hessian matrix at `x` depends only on the function near `x`
private lemma hessianMatrix_congr {g₁ g₂ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (h : g₁ =ᶠ[𝓝 x] g₂) :
    hessianMatrix g₁ x = hessianMatrix g₂ x := by
  ext i j
  rw [hessianMatrix_apply, hessianMatrix_apply]
  apply Filter.EventuallyEq.deriv_eq
  have hc : Continuous fun q : ℝ × ℝ => x + q.1 • Pi.single i (1 : ℝ) + q.2 • Pi.single j 1 := by
    fun_prop
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
      g₁ (x + q.1 • Pi.single i (1 : ℝ) + q.2 • Pi.single j 1) =
        g₂ (x + q.1 • Pi.single i (1 : ℝ) + q.2 • Pi.single j 1) := by
    have ht := hc.tendsto ((0 : ℝ), (0 : ℝ))
    simp only [zero_smul, add_zero] at ht
    exact ht.eventually h
  filter_upwards [hev.curry_nhds] with s hs
  exact Filter.EventuallyEq.deriv_eq hs

-- the Hessian matrix through Fréchet derivatives, for a function differentiable near `x` whose
-- directional derivative along `e_j` is differentiable at `x`
private lemma hessianMatrix_eq_fderiv {g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y) {i j : Fin 2}
    (hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ g y (Pi.single j 1)) x) :
    hessianMatrix g x i j =
      fderiv ℝ (fun y => fderiv ℝ g y (Pi.single j 1)) x (Pi.single i 1) := by
  rw [hessianMatrix_apply]
  have hc : Continuous fun s : ℝ => x + s • Pi.single i (1 : ℝ) := by fun_prop
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (x + s • Pi.single i (1 : ℝ)) := by
    have := hc.continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, show x + (0 : ℝ) • Pi.single i (1 : ℝ) = x by simp] at this
    exact this.eventually hd
  have hinner : (fun s : ℝ => deriv (fun t : ℝ =>
      g (x + s • Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ))) 0) =ᶠ[𝓝 0]
      fun s => fderiv ℝ g (x + s • Pi.single i (1 : ℝ)) (Pi.single j 1) := by
    filter_upwards [hev] with s hs
    have hline : HasDerivAt (fun t : ℝ => x + s • Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ))
        (Pi.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add
        (x + s • Pi.single i (1 : ℝ))
    have := (hs.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).deriv
    simpa [Function.comp_def] using this
  rw [hinner.deriv_eq]
  have hline : HasDerivAt (fun s : ℝ => x + s • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have := (hd2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).deriv
  simpa [Function.comp_def] using this




/-! ## C. Calculus on an open set of space-time -/

variable {U : Set X}

-- the time derivative of a slice at a point of `U`
private lemma deriv_slice_time_of_mem {W : X → ℝ} (hW : ContDiffOn ℝ ∞ W U) (hU : IsOpen U)
    {x : Fin 2 → ℝ} {t : ℝ} (hp : (x, t) ∈ U) :
    deriv (fun s => W (x, s)) t = fderiv ℝ W (x, t) tm :=
  deriv_slice_time ((hW.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))

private lemma deriv_deriv_slice_time_of_mem {W : X → ℝ} (hW : ContDiffOn ℝ ∞ W U) (hU : IsOpen U)
    {x : Fin 2 → ℝ} {t : ℝ} (hp : (x, t) ∈ U) :
    deriv (fun s => deriv (fun r => W (x, r)) s) t =
      fderiv ℝ (fun q => fderiv ℝ W q tm) (x, t) tm := by
  have hc : Continuous fun s : ℝ => ((x, s) : X) := by fun_prop
  have hev : ∀ᶠ s in 𝓝 t, ((x, s) : X) ∈ U := hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
  have h : (fun s => deriv (fun r => W (x, r)) s) =ᶠ[𝓝 t] fun s => fderiv ℝ W (x, s) tm := by
    filter_upwards [hev] with s hs
    exact deriv_slice_time_of_mem hW hU hs
  rw [h.deriv_eq]
  exact deriv_slice_time_of_mem
    ((hW.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply (contDiffOn_const (c := tm))) hU hp

-- the spatial Hessian of a slice at a point of `U`
private lemma hessianMatrix_slice_of_mem {W : X → ℝ} (hW : ContDiffOn ℝ ∞ W U) (hU : IsOpen U)
    {x : Fin 2 → ℝ} {t : ℝ} (hp : (x, t) ∈ U) (i j : Fin 2) :
    hessianMatrix (fun y => W (y, t)) x i j =
      fderiv ℝ (fun q => fderiv ℝ W q (sp j)) (x, t) (sp i) := by
  have hc : Continuous fun y : Fin 2 → ℝ => ((y, t) : X) := by fun_prop
  have hev : ∀ᶠ y in 𝓝 x, ((y, t) : X) ∈ U := hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
  have hdir : (fun y => fderiv ℝ (fun z => W (z, t)) y (Pi.single j 1)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ W (y, t) (sp j) := by
    filter_upwards [hev] with y hy
    exact fderiv_slice_space ((hW.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) _
  have hG : DifferentiableAt ℝ (fun q => fderiv ℝ W q (sp j)) (x, t) :=
    (((hW.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const).contDiffAt
      (hU.mem_nhds hp)).differentiableAt (by simp)
  rw [hessianMatrix_eq_fderiv, hdir.fderiv_eq]
  · exact fderiv_slice_space hG _
  · filter_upwards [hev] with y hy
    exact ((hW.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).comp y (by fun_prop)
  · refine (DifferentiableAt.congr_of_eventuallyEq ?_ hdir)
    have hf : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => ((y, t) : X)) x := by fun_prop
    exact DifferentiableAt.comp x (f := fun y : Fin 2 → ℝ => ((y, t) : X)) hG hf



private lemma contDiffOn_lap {W : X → ℝ} (hW : ContDiffOn ℝ ∞ W U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (Lap W) U :=
  ContDiffOn.sum fun i _ => ((((hW.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
    (contDiffOn_const (c := sp i))).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
      (contDiffOn_const (c := sp i)))

private lemma trace_hessianMatrix_slice_of_mem {W : X → ℝ} (hW : ContDiffOn ℝ ∞ W U) (hU : IsOpen U)
    {x : Fin 2 → ℝ} {t : ℝ} (hp : (x, t) ∈ U) :
    (hessianMatrix (fun y => W (y, t)) x).trace = (Lap W) (x, t) := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.sum_congr rfl fun i _ => hessianMatrix_slice_of_mem hW hU hp i i

private lemma bilaplacian_slice_of_mem {W : X → ℝ} (hW : ContDiffOn ℝ ∞ W U) (hU : IsOpen U)
    {x : Fin 2 → ℝ} {t : ℝ} (hp : (x, t) ∈ U) :
    (hessianMatrix (fun y => (hessianMatrix (fun z => W (z, t)) y).trace) x).trace =
      (Lap (Lap W)) (x, t) := by
  have hc : Continuous fun y : Fin 2 → ℝ => ((y, t) : X) := by fun_prop
  have hev : ∀ᶠ y in 𝓝 x, ((y, t) : X) ∈ U := hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
  have h : (fun y => (hessianMatrix (fun z => W (z, t)) y).trace) =ᶠ[𝓝 x]
      fun y => (Lap W) (y, t) := by
    filter_upwards [hev] with y hy
    exact trace_hessianMatrix_slice_of_mem hW hU hy
  rw [hessianMatrix_congr h]
  exact trace_hessianMatrix_slice_of_mem (contDiffOn_lap hW hU) hU hp



-- integration by parts against a test function supported in `U`
private lemma integral_mul_fderiv_eq_neg {G Ψ : X → ℝ} (hG : ContDiffOn ℝ ∞ G U) (hU : IsOpen U)
    (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) (hΨU : tsupport Ψ ⊆ U) (v : X) :
    ∫ p, G p * fderiv ℝ Ψ p v = -∫ p, fderiv ℝ G p v * Ψ p := by
  have hGc : ContinuousOn G U := hG.continuousOn
  have hG'c : ContinuousOn (fun p => fderiv ℝ G p v) U :=
    ((hG.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const).continuousOn
  have hΨ'c : Continuous fun p => fderiv ℝ Ψ p v :=
    (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hts' : tsupport (fun p => fderiv ℝ Ψ p v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ v).trans hΨU
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · refine Continuous.integrable_of_hasCompactSupport ?_ hΨc.mul_left
    exact (hG'c.mul hΨ.continuous.continuousOn).continuous_of_tsupport_subset hU
      (tsupport_mul_subset_right.trans hΨU)
  · refine Continuous.integrable_of_hasCompactSupport ?_ (hΨc.fderiv_apply (𝕜 := ℝ) v).mul_left
    exact (hGc.mul hΨ'c.continuousOn).continuous_of_tsupport_subset hU
      (tsupport_mul_subset_right.trans hts')
  · refine Continuous.integrable_of_hasCompactSupport ?_ hΨc.mul_left
    exact (hGc.mul hΨ.continuous.continuousOn).continuous_of_tsupport_subset hU
      (tsupport_mul_subset_right.trans hΨU)
  · exact fun p hp => (hG.contDiffAt (hU.mem_nhds (hΨU hp))).differentiableAt (by simp)
  · exact fun p _ => (hΨ.differentiable (by simp)) p


-- symmetry of second derivatives on `U`
private lemma dir_comm {W : X → ℝ} (hW : ContDiffOn ℝ ∞ W U) (hU : IsOpen U) (v w : X) :
    EqOn (fun q => fderiv ℝ (fun r => fderiv ℝ W r w) q v)
      (fun q => fderiv ℝ (fun r => fderiv ℝ W r v) q w) U := fun p hp => by
  have hc : ContDiffAt ℝ ∞ W p := hW.contDiffAt (hU.mem_nhds hp)
  have hd : DifferentiableAt ℝ (fderiv ℝ W) p :=
    (hc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have key : ∀ a b : X, fderiv ℝ (fun r => fderiv ℝ W r b) p a = fderiv ℝ (fderiv ℝ W) p a b := by
    intro a b
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const b p)).fderiv]
    simp
  simp only [key]
  exact hc.isSymmSndFDerivAt (by simp) v w

-- the fourth-order term: the sum over ordered pairs is the bi-Laplacian on `U`
private lemma sum_dir_four_eq {W : X → ℝ} (hW : ContDiffOn ℝ ∞ W U) (hU : IsOpen U) :
    EqOn (fun p => ∑ i : Fin 2, ∑ j : Fin 2, fderiv ℝ (fun q => fderiv ℝ
        (fun r => fderiv ℝ (fun s => fderiv ℝ W s (sp j)) r (sp i)) q (sp i)) p (sp j))
      (Lap (Lap W)) U := by
  have hD : ∀ v, ContDiffOn ℝ ∞ (fun q => fderiv ℝ W q v) U := fun _ =>
    (hW.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const
  have hDD : ∀ v w, ContDiffOn ℝ ∞ (fun q => fderiv ℝ (fun r => fderiv ℝ W r w) q v) U :=
    fun v w => ((hD w).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply (contDiffOn_const (c := v))
  -- step 1: `D_i D_i D_j W = D_j D_i D_i W` on `U`
  have h1 : ∀ i j : Fin 2, EqOn
      (fun q => fderiv ℝ (fun r => fderiv ℝ (fun s => fderiv ℝ W s (sp j)) r (sp i)) q (sp i))
      (fun q => fderiv ℝ (fun r => fderiv ℝ (fun s => fderiv ℝ W s (sp i)) r (sp i)) q (sp j))
      U := by
    intro i j p hp
    have e1 := congrArg (fun L : X →L[ℝ] ℝ => L (sp i))
      ((dir_comm hW hU (sp i) (sp j)).eventuallyEq_of_mem (hU.mem_nhds hp)).fderiv_eq
    have e2 := dir_comm (hD (sp i)) hU (sp i) (sp j) hp
    simp only at e1 e2 ⊢
    rw [e1, e2]
  -- step 2: apply `D_j`
  have h2 : ∀ i j : Fin 2, ∀ p ∈ U,
      fderiv ℝ (fun q => fderiv ℝ (fun r => fderiv ℝ (fun s => fderiv ℝ W s (sp j)) r (sp i)) q
        (sp i)) p (sp j) =
      fderiv ℝ (fun q => fderiv ℝ (fun r => fderiv ℝ (fun s => fderiv ℝ W s (sp i)) r (sp i)) q
        (sp j)) p (sp j) := fun i j p hp => congrArg (fun L : X →L[ℝ] ℝ => L (sp j))
    ((h1 i j).eventuallyEq_of_mem (hU.mem_nhds hp)).fderiv_eq
  intro p hp
  simp only [h2 _ _ p hp]
  -- step 3: linearity
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsum : ∀ F : Fin 2 → X → ℝ, (∀ i, ContDiffOn ℝ ∞ (F i) U) → ∀ v, EqOn
      (fun q => fderiv ℝ (fun r => ∑ i, F i r) q v) (fun q => ∑ i, fderiv ℝ (F i) q v) U :=
    fun F hF v q hq => by
      simp only
      rw [fderiv_fun_sum fun i _ =>
        ((hF i).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)]
      simp
  have e3 := hsum (fun i q => fderiv ℝ (fun r => fderiv ℝ W r (sp i)) q (sp i))
    (fun _ => hDD _ _) (sp j)
  have e4 := congrArg (fun L : X →L[ℝ] ℝ => L (sp j))
    (e3.eventuallyEq_of_mem (hU.mem_nhds hp)).fderiv_eq
  have e5 := hsum (fun i q => fderiv ℝ (fun r => fderiv ℝ
    (fun s => fderiv ℝ W s (sp i)) r (sp i)) q (sp j))
    (fun _ => ((hDD _ _).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const)
    (sp j) hp
  simp only at e4 e5 ⊢
  rw [e4, e5]


-- a product of a function continuous on `U` and a compactly supported continuous function
-- whose topological support lies in `U` is integrable
private lemma integrable_mul_of_tsupport {G Ψ : X → ℝ} (hU : IsOpen U) (hG : ContinuousOn G U)
    (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ) (hΨU : tsupport Ψ ⊆ U) :
    Integrable fun p => G p * Ψ p :=
  Continuous.integrable_of_hasCompactSupport
    ((hG.mul hΨ.continuousOn).continuous_of_tsupport_subset hU
      (tsupport_mul_subset_right.trans hΨU)) hΨc.mul_left

private lemma hessianMatrix_zero (x : Fin 2 → ℝ) :
    hessianMatrix (fun _ : Fin 2 → ℝ => (0 : ℝ)) x = 0 := by
  ext i j
  simp [hessianMatrix_apply]

/-! ## D. The first variation of the action -/

-- the time derivative and spatial Hessian of `u + ε φ` at a point outside `tsupport φ`
private lemma deriv_time_add_of_not_mem {u φ : (Fin 2 → ℝ) → ℝ → ℝ} {x : Fin 2 → ℝ} {t : ℝ}
    (hp : ((x, t) : X) ∉ tsupport (Function.uncurry φ)) (ε : ℝ) :
    deriv (fun s => (u + ε • φ) x s) t = deriv (fun s => u x s) t + ε * deriv (fun s => φ x s) t
      := by
  have h0 : (fun s => Function.uncurry φ (x, s)) =ᶠ[𝓝 t] 0 :=
    (show Continuous fun s : ℝ => ((x, s) : X) by fun_prop).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hp)
  have hφ : deriv (fun s => φ x s) t = 0 := by
    rw [show (fun s => φ x s) = fun s => Function.uncurry φ (x, s) from rfl, h0.deriv_eq]
    simp
  have hu : (fun s => (u + ε • φ) x s) =ᶠ[𝓝 t] fun s => u x s := by
    filter_upwards [h0] with s hs
    simp only [Function.uncurry_apply_pair, Pi.zero_apply] at hs
    simp [hs]
  rw [hu.deriv_eq, hφ, mul_zero, add_zero]

private lemma hessianMatrix_add_of_not_mem {u φ : (Fin 2 → ℝ) → ℝ → ℝ} {x : Fin 2 → ℝ} {t : ℝ}
    (hp : ((x, t) : X) ∉ tsupport (Function.uncurry φ)) (ε : ℝ) :
    hessianMatrix (fun y => (u + ε • φ) y t) x =
      hessianMatrix (fun y => u y t) x + ε • hessianMatrix (fun y => φ y t) x := by
  have h0 : (fun y => Function.uncurry φ (y, t)) =ᶠ[𝓝 x] 0 :=
    (show Continuous fun y : Fin 2 → ℝ => ((y, t) : X) by fun_prop).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hp)
  have hφ : hessianMatrix (fun y => φ y t) x = 0 := by
    rw [show (fun y => φ y t) = fun y => Function.uncurry φ (y, t) from rfl, hessianMatrix_congr h0]
    exact hessianMatrix_zero x
  have hu : (fun y => (u + ε • φ) y t) =ᶠ[𝓝 x] fun y => u y t := by
    filter_upwards [h0] with y hy
    simp only [Function.uncurry_apply_pair, Pi.zero_apply] at hy
    simp [hy]
  rw [hessianMatrix_congr hu, hφ, smul_zero, add_zero]

-- linearity of a directional derivative on `U`
private lemma dir_add_smul {A B : X → ℝ} (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hU : IsOpen U) (ε : ℝ) (v : X) :
    EqOn (fun q => fderiv ℝ (fun r => A r + ε * B r) q v)
      (fun q => fderiv ℝ A q v + ε * fderiv ℝ B q v) U := fun q hq => by
  have hA' := ((hA.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hB' := ((hB.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (A + fun y => ε * B y) q v = _
  rw [(hA'.add (hB'.const_mul ε)).fderiv]
  simp

-- the time derivative and spatial Hessian of `u + ε φ` at a point of `U`, for `u` smooth on the
-- open set `U` and `φ` smooth
private lemma deriv_time_add_of_mem {u φ : (Fin 2 → ℝ) → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) U) (hU : IsOpen U)
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) {x : Fin 2 → ℝ} {t : ℝ} (hp : ((x, t) : X) ∈ U)
    (ε : ℝ) :
    deriv (fun s => (u + ε • φ) x s) t = deriv (fun s => u x s) t + ε * deriv (fun s => φ x s) t
      := by
  have hc : DifferentiableAt ℝ (fun s : ℝ => ((x, s) : X)) t := by fun_prop
  have hu' : DifferentiableAt ℝ (fun s => u x s) t :=
    DifferentiableAt.comp t (f := fun s : ℝ => ((x, s) : X))
      ((hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)) hc
  have hφ' : DifferentiableAt ℝ (fun s => φ x s) t :=
    DifferentiableAt.comp t (f := fun s : ℝ => ((x, s) : X))
      ((hφ.differentiable (by simp)) _) hc
  have e : (fun s => (u + ε • φ) x s) = fun s => u x s + ε * φ x s := by
    funext s; simp
  rw [e]
  change deriv ((fun s => u x s) + fun s => ε * φ x s) t = _
  rw [deriv_add hu' (hφ'.const_mul ε), deriv_const_mul _ hφ']

private lemma hessianMatrix_add_of_mem {u φ : (Fin 2 → ℝ) → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) U) (hU : IsOpen U)
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) {x : Fin 2 → ℝ} {t : ℝ} (hp : ((x, t) : X) ∈ U)
    (ε : ℝ) :
    hessianMatrix (fun y => (u + ε • φ) y t) x =
      hessianMatrix (fun y => u y t) x + ε • hessianMatrix (fun y => φ y t) x := by
  have hφU : ContDiffOn ℝ ∞ (Function.uncurry φ) U := hφ.contDiffOn
  have hun : Function.uncurry (u + ε • φ) =
      fun r => Function.uncurry u r + ε * Function.uncurry φ r := by
    funext r
    simp [Function.uncurry_def]
  have hW : ContDiffOn ℝ ∞ (Function.uncurry (u + ε • φ)) U := by
    rw [hun]; exact hu.add (contDiffOn_const.mul hφU)
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    show (fun y => (u + ε • φ) y t) = fun y => Function.uncurry (u + ε • φ) (y, t) from rfl,
    show (fun y => u y t) = fun y => Function.uncurry u (y, t) from rfl,
    show (fun y => φ y t) = fun y => Function.uncurry φ (y, t) from rfl,
    hessianMatrix_slice_of_mem hW hU hp, hessianMatrix_slice_of_mem hu hU hp,
    hessianMatrix_slice_of_mem hφU hU hp, hun]
  have e1 := congrArg (fun L : X →L[ℝ] ℝ => L (sp i))
    ((dir_add_smul hu hφU hU ε (sp j)).eventuallyEq_of_mem (hU.mem_nhds hp)).fderiv_eq
  have e2 := dir_add_smul
    ((hu.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply (contDiffOn_const (c := sp j)))
    ((hφU.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply (contDiffOn_const (c := sp j))) hU ε
    (sp i) hp
  simp only at e1 e2
  rw [e1, e2]


-- the action density of `u + ε φ` is a quadratic polynomial in `ε`, for `u` smooth on the open
-- set `U` and `φ` smooth with `tsupport φ ⊆ U`
private lemma actionDensity_add_smul {u φ : (Fin 2 → ℝ) → ℝ → ℝ} (α β : ℝ) (f : (Fin 2 → ℝ) → ℝ → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) U) (hU : IsOpen U)
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (hφU : tsupport (Function.uncurry φ) ⊆ U)
    (ε : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    actionDensity α β f (u + ε • φ) x t = actionDensity α β f u x t
      + 2 * ε * (deriv (fun s => u x s) t * deriv (fun s => φ x s) t
        - α * ∑ i, ∑ j, hessianMatrix (fun y => u y t) x i j * hessianMatrix (fun y => φ y t) x i j
        - β * (hessianMatrix (fun y => u y t) x).trace * (hessianMatrix (fun y => φ y t) x).trace
        + f x t * φ x t)
      + ε ^ 2 * (deriv (fun s => φ x s) t ^ 2
        - α * ∑ i, ∑ j, hessianMatrix (fun y => φ y t) x i j ^ 2
        - β * (hessianMatrix (fun y => φ y t) x).trace ^ 2) := by
  have hT : deriv (fun s => (u + ε • φ) x s) t =
      deriv (fun s => u x s) t + ε * deriv (fun s => φ x s) t := by
    by_cases hp : ((x, t) : X) ∈ tsupport (Function.uncurry φ)
    · exact deriv_time_add_of_mem hu hU hφ (hφU hp) ε
    · exact deriv_time_add_of_not_mem hp ε
  have hH : hessianMatrix (fun y => (u + ε • φ) y t) x =
      hessianMatrix (fun y => u y t) x + ε • hessianMatrix (fun y => φ y t) x := by
    by_cases hp : ((x, t) : X) ∈ tsupport (Function.uncurry φ)
    · exact hessianMatrix_add_of_mem hu hU hφ (hφU hp) ε
    · exact hessianMatrix_add_of_not_mem hp ε
  unfold actionDensity
  rw [hT, hH]
  simp only [Matrix.trace_fin_two, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  ring


-- integration by parts twice against a test function supported in `U`
private lemma integral_mul_fderiv_fderiv_eq {G Ψ : X → ℝ} (hG : ContDiffOn ℝ ∞ G U) (hU : IsOpen U)
    (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) (hΨU : tsupport Ψ ⊆ U) (v w : X) :
    ∫ p, G p * fderiv ℝ (fun q => fderiv ℝ Ψ q w) p v =
      ∫ p, fderiv ℝ (fun q => fderiv ℝ G q v) p w * Ψ p := by
  have hΨ' : ContDiff ℝ ∞ (fun q => fderiv ℝ Ψ q w) :=
    (hΨ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [integral_mul_fderiv_eq_neg hG hU hΨ' (hΨc.fderiv_apply (𝕜 := ℝ) w)
      ((tsupport_fderiv_apply_subset ℝ w).trans hΨU) v,
    integral_mul_fderiv_eq_neg ((hG.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
      (contDiffOn_const (c := v))) hU hΨ hΨc hΨU w, neg_neg]

-- the iterated integral over `I` and `Ω` of an integrable function is its integral over `Ω × I`
private lemma integral_integral_eq_setIntegral {Ω : Set (Fin 2 → ℝ)} {I : Set ℝ} {F : X → ℝ}
    (hF : IntegrableOn F (Ω ×ˢ I)) :
    ∫ t in I, ∫ x in Ω, F (x, t) = ∫ p in Ω ×ˢ I, F p := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm F hF]


-- facts about the derivatives of a test function supported in `U`
private lemma test_dir {Ψ : X → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (hΨU : tsupport Ψ ⊆ U) (v : X) :
    ContDiff ℝ ∞ (fun q => fderiv ℝ Ψ q v) ∧ HasCompactSupport (fun q => fderiv ℝ Ψ q v) ∧
      tsupport (fun q => fderiv ℝ Ψ q v) ⊆ U :=
  ⟨(hΨ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hΨc.fderiv_apply (𝕜 := ℝ) v, (tsupport_fderiv_apply_subset ℝ v).trans hΨU⟩

private lemma deriv_time_of_not_mem {φ : (Fin 2 → ℝ) → ℝ → ℝ} {x : Fin 2 → ℝ} {t : ℝ}
    (hp : ((x, t) : X) ∉ tsupport (Function.uncurry φ)) : deriv (fun s => φ x s) t = 0 := by
  have h0 : (fun s => Function.uncurry φ (x, s)) =ᶠ[𝓝 t] 0 :=
    (show Continuous fun s : ℝ => ((x, s) : X) by fun_prop).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hp)
  rw [show (fun s => φ x s) = fun s => Function.uncurry φ (x, s) from rfl, h0.deriv_eq]
  simp

private lemma hessianMatrix_of_not_mem {φ : (Fin 2 → ℝ) → ℝ → ℝ} {x : Fin 2 → ℝ} {t : ℝ}
    (hp : ((x, t) : X) ∉ tsupport (Function.uncurry φ)) : hessianMatrix (fun y => φ y t) x = 0 := by
  have h0 : (fun y => Function.uncurry φ (y, t)) =ᶠ[𝓝 x] 0 :=
    (show Continuous fun y : Fin 2 → ℝ => ((y, t) : X) by fun_prop).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hp)
  rw [show (fun y => φ y t) = fun y => Function.uncurry φ (y, t) from rfl, hessianMatrix_congr h0]
  exact hessianMatrix_zero x


-- the time derivative, spatial Hessian and spatial Laplacian of a function smooth on the open set
-- `U`, at a point of `U`, through Fréchet derivatives on space-time
private lemma deriv_time_curried {u : (Fin 2 → ℝ) → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) U)
    (hU : IsOpen U) {x : Fin 2 → ℝ} {t : ℝ} (hp : ((x, t) : X) ∈ U) :
    deriv (fun s => u x s) t = fderiv ℝ (Function.uncurry u) (x, t) tm :=
  deriv_slice_time_of_mem hu hU hp

private lemma hessianMatrix_curried {u : (Fin 2 → ℝ) → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) U) (hU : IsOpen U) {x : Fin 2 → ℝ} {t : ℝ}
    (hp : ((x, t) : X) ∈ U) (i j : Fin 2) :
    hessianMatrix (fun y => u y t) x i j =
      fderiv ℝ (fun q => fderiv ℝ (Function.uncurry u) q (sp j)) (x, t) (sp i) :=
  hessianMatrix_slice_of_mem hu hU hp i j

private lemma trace_hessianMatrix_curried {u : (Fin 2 → ℝ) → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) U) (hU : IsOpen U) {x : Fin 2 → ℝ} {t : ℝ}
    (hp : ((x, t) : X) ∈ U) :
    (hessianMatrix (fun y => u y t) x).trace = (Lap (Function.uncurry u)) (x, t) :=
  trace_hessianMatrix_slice_of_mem hu hU hp

-- the integrand of the first variation, written with derivatives on space-time
private lemma firstVariation_eq {u φ f : (Fin 2 → ℝ) → ℝ → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) U) (hφ : ContDiff ℝ ∞ (Function.uncurry φ))
    (hφU : tsupport (Function.uncurry φ) ⊆ U) (α β : ℝ) (p : X) :
    deriv (fun s => u p.1 s) p.2 * deriv (fun s => φ p.1 s) p.2
        - α * ∑ i, ∑ j, hessianMatrix (fun y => u y p.2) p.1 i j *
          hessianMatrix (fun y => φ y p.2) p.1 i j
        - β * (hessianMatrix (fun y => u y p.2) p.1).trace *
          (hessianMatrix (fun y => φ y p.2) p.1).trace
        + f p.1 p.2 * φ p.1 p.2 =
      fderiv ℝ (Function.uncurry u) p tm * fderiv ℝ (Function.uncurry φ) p tm
        - α * ∑ i : Fin 2, ∑ j : Fin 2,
          fderiv ℝ (fun q => fderiv ℝ (Function.uncurry u) q (sp j)) p (sp i) *
            fderiv ℝ (fun q => fderiv ℝ (Function.uncurry φ) q (sp j)) p (sp i)
        - β * ∑ k : Fin 2, (Lap (Function.uncurry u)) p *
          fderiv ℝ (fun q => fderiv ℝ (Function.uncurry φ) q (sp k)) p (sp k)
        + f p.1 p.2 * Function.uncurry φ p := by
  obtain ⟨x, t⟩ := p
  simp only
  by_cases hp : ((x, t) : X) ∈ tsupport (Function.uncurry φ)
  · have hpU := hφU hp
    have hφ' : ContDiffOn ℝ ∞ (Function.uncurry φ) univ := hφ.contDiffOn
    simp only [deriv_time_curried hu hU hpU, deriv_time_curried hφ' isOpen_univ (mem_univ _),
      trace_hessianMatrix_curried hu hU hpU,
      trace_hessianMatrix_curried hφ' isOpen_univ (mem_univ _),
      hessianMatrix_curried hu hU hpU, hessianMatrix_curried hφ' isOpen_univ (mem_univ _),
      Function.uncurry_apply_pair, Fin.sum_univ_two]
    ring
  · have h1 : ∀ v : X, fderiv ℝ (Function.uncurry φ) (x, t) v = 0 := fun v => by
      simp [fderiv_of_notMem_tsupport ℝ hp]
    have h2 : ∀ v w : X, fderiv ℝ (fun q => fderiv ℝ (Function.uncurry φ) q w) (x, t) v = 0 :=
      fun v w => by
        simp [fderiv_of_notMem_tsupport ℝ (fun h => hp ((tsupport_fderiv_apply_subset ℝ w) h))]
    have h0 : φ x t = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) hp
    simp only [deriv_time_of_not_mem hp, hessianMatrix_of_not_mem hp, h0, h1, h2,
      Matrix.zero_apply, Matrix.trace_zero, Function.uncurry_apply_pair]
    simp


-- the first variation, integrated by parts
private lemma integral_firstVariation {W Φ F : X → ℝ} (hU : IsOpen U) (hW : ContDiffOn ℝ ∞ W U)
    (hF : ContinuousOn F U) (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hΦU : tsupport Φ ⊆ U) (α β : ℝ) :
    ∫ p, (fderiv ℝ W p tm * fderiv ℝ Φ p tm
        - α * ∑ i : Fin 2, ∑ j : Fin 2,
          fderiv ℝ (fun q => fderiv ℝ W q (sp j)) p (sp i) *
            fderiv ℝ (fun q => fderiv ℝ Φ q (sp j)) p (sp i)
        - β * ∑ k : Fin 2, (Lap W) p * fderiv ℝ (fun q => fderiv ℝ Φ q (sp k)) p (sp k)
        + F p * Φ p) =
      ∫ p, (-fderiv ℝ (fun q => fderiv ℝ W q tm) p tm - (α + β) * (Lap (Lap W)) p + F p) * Φ p := by
  -- the test functions and their derivatives
  have hT1 := test_dir hΦ hΦc hΦU
  have hT2 : ∀ v w : X, ContDiff ℝ ∞ (fun p => fderiv ℝ (fun q => fderiv ℝ Φ q w) p v) ∧
      HasCompactSupport (fun p => fderiv ℝ (fun q => fderiv ℝ Φ q w) p v) ∧
      tsupport (fun p => fderiv ℝ (fun q => fderiv ℝ Φ q w) p v) ⊆ U :=
    fun v w => test_dir (hT1 w).1 (hT1 w).2.1 (hT1 w).2.2 v
  have hDW : ∀ v, ContDiffOn ℝ ∞ (fun q => fderiv ℝ W q v) U := fun _ =>
    (hW.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const
  have hDDW : ∀ v w, ContDiffOn ℝ ∞ (fun q => fderiv ℝ (fun r => fderiv ℝ W r w) q v) U :=
    fun _ w => ((hDW w).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const
  have hL := contDiffOn_lap hW hU
  have hLL := contDiffOn_lap hL hU
  -- integrability
  have iA : Integrable fun p => fderiv ℝ W p tm * fderiv ℝ Φ p tm :=
    integrable_mul_of_tsupport hU (hDW tm).continuousOn (hT1 tm).1.continuous (hT1 tm).2.1
      (hT1 tm).2.2
  have iB : ∀ i j : Fin 2, Integrable fun p => fderiv ℝ (fun q => fderiv ℝ W q (sp j)) p (sp i) *
      fderiv ℝ (fun q => fderiv ℝ Φ q (sp j)) p (sp i) := fun i j =>
    integrable_mul_of_tsupport hU (hDDW _ _).continuousOn (hT2 _ _).1.continuous (hT2 _ _).2.1
      (hT2 _ _).2.2
  have iC : ∀ k : Fin 2, Integrable fun p => (Lap W) p *
      fderiv ℝ (fun q => fderiv ℝ Φ q (sp k)) p (sp k) := fun k =>
    integrable_mul_of_tsupport hU hL.continuousOn (hT2 _ _).1.continuous (hT2 _ _).2.1
      (hT2 _ _).2.2
  have iE : Integrable fun p => F p * Φ p :=
    integrable_mul_of_tsupport hU hF hΦ.continuous hΦc hΦU
  have iTT : Integrable fun p => fderiv ℝ (fun q => fderiv ℝ W q tm) p tm * Φ p :=
    integrable_mul_of_tsupport hU (hDDW _ _).continuousOn hΦ.continuous hΦc hΦU
  have iLL : Integrable fun p => (Lap (Lap W)) p * Φ p :=
    integrable_mul_of_tsupport hU hLL.continuousOn hΦ.continuous hΦc hΦU
  have iB' : ∀ i j : Fin 2, Integrable fun p => fderiv ℝ (fun q => fderiv ℝ
      (fun r => fderiv ℝ (fun s => fderiv ℝ W s (sp j)) r (sp i)) q (sp i)) p (sp j) * Φ p :=
    fun i j => integrable_mul_of_tsupport hU
      (((((hDDW _ _).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
        contDiffOn_const).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
          contDiffOn_const).continuousOn hΦ.continuous hΦc hΦU
  have iC' : ∀ k : Fin 2, Integrable fun p => fderiv ℝ (fun q => fderiv ℝ (Lap W) q (sp k)) p
      (sp k) * Φ p := fun k => integrable_mul_of_tsupport hU
        ((((hL.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
          contDiffOn_const).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
            contDiffOn_const).continuousOn hΦ.continuous hΦc hΦU
  -- integration by parts, term by term
  have eA : ∫ p, fderiv ℝ W p tm * fderiv ℝ Φ p tm =
      -∫ p, fderiv ℝ (fun q => fderiv ℝ W q tm) p tm * Φ p :=
    integral_mul_fderiv_eq_neg (hDW tm) hU hΦ hΦc hΦU tm
  have eB : ∫ p, ∑ i : Fin 2, ∑ j : Fin 2,
      fderiv ℝ (fun q => fderiv ℝ W q (sp j)) p (sp i) *
        fderiv ℝ (fun q => fderiv ℝ Φ q (sp j)) p (sp i) = ∫ p, (Lap (Lap W)) p * Φ p := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iB i j]
    rw [Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => iB i j]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      integral_mul_fderiv_fderiv_eq (hDDW (sp i) (sp j)) hU hΦ hΦc hΦU (sp i) (sp j)]
    rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => iB' i j).symm]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iB' i j]
    congr 1
    funext p
    simp_rw [← Finset.sum_mul]
    by_cases hp : p ∈ U
    · have e := sum_dir_four_eq hW hU hp
      simp only at e
      rw [e]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hΦU h)), mul_zero, mul_zero]
  have eC : ∫ p, ∑ k : Fin 2, (Lap W) p * fderiv ℝ (fun q => fderiv ℝ Φ q (sp k)) p (sp k) =
      ∫ p, (Lap (Lap W)) p * Φ p := by
    rw [integral_finsetSum _ fun k _ => iC k]
    rw [Finset.sum_congr rfl fun k _ =>
      integral_mul_fderiv_fderiv_eq hL hU hΦ hΦc hΦU (sp k) (sp k)]
    rw [← integral_finsetSum _ fun k _ => iC' k]
    congr 1
    funext p
    rw [← Finset.sum_mul]
  -- assemble
  have iBsum : Integrable fun p => ∑ i : Fin 2, ∑ j : Fin 2,
      fderiv ℝ (fun q => fderiv ℝ W q (sp j)) p (sp i) *
        fderiv ℝ (fun q => fderiv ℝ Φ q (sp j)) p (sp i) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iB i j
  have iCsum : Integrable fun p => ∑ k : Fin 2, (Lap W) p *
      fderiv ℝ (fun q => fderiv ℝ Φ q (sp k)) p (sp k) :=
    integrable_finsetSum _ fun k _ => iC k
  have i1 : Integrable fun p => fderiv ℝ W p tm * fderiv ℝ Φ p tm
      - α * ∑ i : Fin 2, ∑ j : Fin 2, fderiv ℝ (fun q => fderiv ℝ W q (sp j)) p (sp i) *
        fderiv ℝ (fun q => fderiv ℝ Φ q (sp j)) p (sp i) := iA.sub (iBsum.const_mul α)
  have i2 : Integrable fun p => fderiv ℝ W p tm * fderiv ℝ Φ p tm
      - α * ∑ i : Fin 2, ∑ j : Fin 2, fderiv ℝ (fun q => fderiv ℝ W q (sp j)) p (sp i) *
        fderiv ℝ (fun q => fderiv ℝ Φ q (sp j)) p (sp i)
      - β * ∑ k : Fin 2, (Lap W) p * fderiv ℝ (fun q => fderiv ℝ Φ q (sp k)) p (sp k) :=
    i1.sub (iCsum.const_mul β)
  rw [integral_add i2 iE, integral_sub i1 (iCsum.const_mul β),
    integral_sub iA (iBsum.const_mul α), integral_const_mul, integral_const_mul, eA, eB, eC]
  have e2 : (fun p => (-fderiv ℝ (fun q => fderiv ℝ W q tm) p tm - (α + β) * (Lap (Lap W)) p +
      F p) * Φ p) = fun p => -(fderiv ℝ (fun q => fderiv ℝ W q tm) p tm * Φ p) -
        (α + β) * ((Lap (Lap W)) p * Φ p) + F p * Φ p := by
    funext p; ring
  have iTTn : Integrable fun p => -(fderiv ℝ (fun q => fderiv ℝ W q tm) p tm * Φ p) := iTT.neg
  have i3 : Integrable fun p => -(fderiv ℝ (fun q => fderiv ℝ W q tm) p tm * Φ p) -
      (α + β) * ((Lap (Lap W)) p * Φ p) := iTTn.sub (iLL.const_mul _)
  rw [e2, integral_add i3 iE, integral_sub iTTn (iLL.const_mul _), integral_neg,
    integral_const_mul]
  ring


-- the space-time integrand of the first variation is integrable
private lemma integrable_firstVariation {W Φ F : X → ℝ} (hU : IsOpen U) (hW : ContDiffOn ℝ ∞ W U)
    (hF : ContinuousOn F U) (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hΦU : tsupport Φ ⊆ U) (α β : ℝ) :
    Integrable fun p => fderiv ℝ W p tm * fderiv ℝ Φ p tm
        - α * ∑ i : Fin 2, ∑ j : Fin 2,
          fderiv ℝ (fun q => fderiv ℝ W q (sp j)) p (sp i) *
            fderiv ℝ (fun q => fderiv ℝ Φ q (sp j)) p (sp i)
        - β * ∑ k : Fin 2, (Lap W) p * fderiv ℝ (fun q => fderiv ℝ Φ q (sp k)) p (sp k)
        + F p * Φ p := by
  have hT1 := test_dir hΦ hΦc hΦU
  have hT2 : ∀ v w : X, ContDiff ℝ ∞ (fun p => fderiv ℝ (fun q => fderiv ℝ Φ q w) p v) ∧
      HasCompactSupport (fun p => fderiv ℝ (fun q => fderiv ℝ Φ q w) p v) ∧
      tsupport (fun p => fderiv ℝ (fun q => fderiv ℝ Φ q w) p v) ⊆ U :=
    fun v w => test_dir (hT1 w).1 (hT1 w).2.1 (hT1 w).2.2 v
  have hDW : ∀ v, ContDiffOn ℝ ∞ (fun q => fderiv ℝ W q v) U := fun _ =>
    (hW.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const
  have iA : Integrable fun p => fderiv ℝ W p tm * fderiv ℝ Φ p tm :=
    integrable_mul_of_tsupport hU (hDW tm).continuousOn (hT1 tm).1.continuous (hT1 tm).2.1
      (hT1 tm).2.2
  have iBsum : Integrable fun p => ∑ i : Fin 2, ∑ j : Fin 2,
      fderiv ℝ (fun q => fderiv ℝ W q (sp j)) p (sp i) *
        fderiv ℝ (fun q => fderiv ℝ Φ q (sp j)) p (sp i) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_mul_of_tsupport hU
        (((hDW _).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const).continuousOn
        (hT2 _ _).1.continuous (hT2 _ _).2.1 (hT2 _ _).2.2
  have iCsum : Integrable fun p => ∑ k : Fin 2, (Lap W) p *
      fderiv ℝ (fun q => fderiv ℝ Φ q (sp k)) p (sp k) :=
    integrable_finsetSum _ fun k _ => integrable_mul_of_tsupport hU
      (contDiffOn_lap hW hU).continuousOn (hT2 _ _).1.continuous (hT2 _ _).2.1 (hT2 _ _).2.2
  exact ((iA.sub (iBsum.const_mul α)).sub (iCsum.const_mul β)).add
    (integrable_mul_of_tsupport hU hF hΦ.continuous hΦc hΦU)

-- the second-order term of the action of `u + ε φ` is integrable
private lemma integrable_secondVariation {φ : (Fin 2 → ℝ) → ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (hφc : HasCompactSupport (Function.uncurry φ))
    (α β : ℝ) :
    Integrable fun p : X => deriv (fun s => φ p.1 s) p.2 ^ 2
        - α * ∑ i, ∑ j, hessianMatrix (fun y => φ y p.2) p.1 i j ^ 2
        - β * (hessianMatrix (fun y => φ y p.2) p.1).trace ^ 2 := by
  have hφ' : ContDiffOn ℝ ∞ (Function.uncurry φ) univ := hφ.contDiffOn
  have hT1 := test_dir hφ hφc (subset_univ _)
  have hT2 : ∀ v w : X,
      ContDiff ℝ ∞ (fun p => fderiv ℝ (fun q => fderiv ℝ (Function.uncurry φ) q w) p v) ∧
      HasCompactSupport (fun p => fderiv ℝ (fun q => fderiv ℝ (Function.uncurry φ) q w) p v) ∧
      tsupport (fun p => fderiv ℝ (fun q => fderiv ℝ (Function.uncurry φ) q w) p v) ⊆ univ :=
    fun v w => test_dir (hT1 w).1 (hT1 w).2.1 (hT1 w).2.2 v
  have e : (fun p : X => deriv (fun s => φ p.1 s) p.2 ^ 2
        - α * ∑ i, ∑ j, hessianMatrix (fun y => φ y p.2) p.1 i j ^ 2
        - β * (hessianMatrix (fun y => φ y p.2) p.1).trace ^ 2) =
      fun p => fderiv ℝ (Function.uncurry φ) p tm * fderiv ℝ (Function.uncurry φ) p tm
        - α * ∑ i : Fin 2, ∑ j : Fin 2,
          fderiv ℝ (fun q => fderiv ℝ (Function.uncurry φ) q (sp j)) p (sp i) *
            fderiv ℝ (fun q => fderiv ℝ (Function.uncurry φ) q (sp j)) p (sp i)
        - β * ∑ k : Fin 2, (Lap (Function.uncurry φ)) p *
          fderiv ℝ (fun q => fderiv ℝ (Function.uncurry φ) q (sp k)) p (sp k) := by
    funext p
    obtain ⟨x, t⟩ := p
    simp only [deriv_time_curried hφ' isOpen_univ (mem_univ _),
      hessianMatrix_curried hφ' isOpen_univ (mem_univ _),
      trace_hessianMatrix_curried hφ' isOpen_univ (mem_univ _), Fin.sum_univ_two]
    ring
  rw [e]
  have hL := contDiffOn_lap hφ' isOpen_univ
  refine (((integrable_mul_of_tsupport isOpen_univ (hT1 tm).1.continuous.continuousOn
    (hT1 tm).1.continuous (hT1 tm).2.1 (hT1 tm).2.2).sub ?_).sub ?_)
  · exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_mul_of_tsupport isOpen_univ (hT2 _ _).1.continuous.continuousOn
        (hT2 _ _).1.continuous (hT2 _ _).2.1 (hT2 _ _).2.2).const_mul α
  · exact (integrable_finsetSum _ fun k _ => integrable_mul_of_tsupport isOpen_univ
      hL.continuousOn (hT2 _ _).1.continuous (hT2 _ _).2.1 (hT2 _ _).2.2).const_mul β


-- the first-variation integrand vanishes outside the topological support of `φ`
private lemma firstVariation_of_not_mem {u φ f : (Fin 2 → ℝ) → ℝ → ℝ} (α β : ℝ) {p : X}
    (hp : p ∉ tsupport (Function.uncurry φ)) :
    deriv (fun s => u p.1 s) p.2 * deriv (fun s => φ p.1 s) p.2
        - α * ∑ i, ∑ j, hessianMatrix (fun y => u y p.2) p.1 i j *
          hessianMatrix (fun y => φ y p.2) p.1 i j
        - β * (hessianMatrix (fun y => u y p.2) p.1).trace *
          (hessianMatrix (fun y => φ y p.2) p.1).trace
        + f p.1 p.2 * φ p.1 p.2 = 0 := by
  obtain ⟨x, t⟩ := p
  have h0 : φ x t = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) hp
  simp only [deriv_time_of_not_mem hp, hessianMatrix_of_not_mem hp, h0, Matrix.zero_apply,
    Matrix.trace_zero]
  simp

-- the action of `u + ε φ` is a quadratic polynomial in `ε`, for `u` smooth on the open set
-- `U ⊆ Ω × I` with integrable action density and `φ` a test function supported in `U`
private lemma action_add_smul {Ω : Set (Fin 2 → ℝ)} {I : Set ℝ} {u φ f : (Fin 2 → ℝ) → ℝ → ℝ}
    {α β : ℝ}
    (hU : IsOpen U) (hUsub : U ⊆ Ω ×ˢ I)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) U) (hf : ContinuousOn (Function.uncurry f) U)
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (hφc : HasCompactSupport (Function.uncurry φ))
    (hφU : tsupport (Function.uncurry φ) ⊆ U)
    (hint : IntegrableOn (fun p : X => actionDensity α β f u p.1 p.2) (Ω ×ˢ I)) (ε : ℝ) :
    action α β f Ω I (u + ε • φ) = action α β f Ω I u
      + ε * (∫ p : X, (deriv (fun s => u p.1 s) p.2 * deriv (fun s => φ p.1 s) p.2
        - α * ∑ i, ∑ j, hessianMatrix (fun y => u y p.2) p.1 i j *
          hessianMatrix (fun y => φ y p.2) p.1 i j
        - β * (hessianMatrix (fun y => u y p.2) p.1).trace *
          (hessianMatrix (fun y => φ y p.2) p.1).trace
        + f p.1 p.2 * φ p.1 p.2))
      + ε ^ 2 * ((1 / 2) * ∫ p in Ω ×ˢ I, (deriv (fun s => φ p.1 s) p.2 ^ 2
        - α * ∑ i, ∑ j, hessianMatrix (fun y => φ y p.2) p.1 i j ^ 2
        - β * (hessianMatrix (fun y => φ y p.2) p.1).trace ^ 2)) := by
  set m : X → ℝ := fun p => deriv (fun s => u p.1 s) p.2 * deriv (fun s => φ p.1 s) p.2
        - α * ∑ i, ∑ j, hessianMatrix (fun y => u y p.2) p.1 i j *
          hessianMatrix (fun y => φ y p.2) p.1 i j
        - β * (hessianMatrix (fun y => u y p.2) p.1).trace *
          (hessianMatrix (fun y => φ y p.2) p.1).trace
        + f p.1 p.2 * φ p.1 p.2 with hm
  set n : X → ℝ := fun p => deriv (fun s => φ p.1 s) p.2 ^ 2
        - α * ∑ i, ∑ j, hessianMatrix (fun y => φ y p.2) p.1 i j ^ 2
        - β * (hessianMatrix (fun y => φ y p.2) p.1).trace ^ 2 with hn
  have im : Integrable m := by
    refine (integrable_firstVariation hU hu hf hφ hφc hφU α β).congr
      (Eventually.of_forall fun p => ?_)
    exact (firstVariation_eq hU hu hφ hφU α β p).symm
  have inn : Integrable n := integrable_secondVariation hφ hφc α β
  have hm0 : ∫ p in Ω ×ˢ I, m p = ∫ p, m p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp =>
      firstVariation_of_not_mem α β fun h => hp (hUsub (hφU h))
  set G : X → ℝ := fun p => actionDensity α β f u p.1 p.2 + 2 * ε * m p + ε ^ 2 * n p with hG
  have iG : IntegrableOn G (Ω ×ˢ I) :=
    (hint.add (im.integrableOn.const_mul _)).add (inn.integrableOn.const_mul _)
  have hiter : (∫ t in I, ∫ x in Ω, actionDensity α β f (u + ε • φ) x t) =
      ∫ t in I, ∫ x in Ω, G (x, t) := by
    congr 1; funext t; congr 1; funext x
    exact actionDensity_add_smul α β f hu hU hφ hφU ε x t
  unfold action
  rw [hiter, integral_integral_eq_setIntegral iG, integral_integral_eq_setIntegral hint]
  have i1 : IntegrableOn (fun p : X => actionDensity α β f u p.1 p.2 + 2 * ε * m p) (Ω ×ˢ I) :=
    hint.add (im.integrableOn.const_mul _)
  rw [hG, integral_add i1 (inn.integrableOn.const_mul _),
    integral_add hint (im.integrableOn.const_mul _), integral_const_mul, integral_const_mul, hm0]
  ring

/-! ## E. The plate equation -/

/-- **Euler–Lagrange equation of the plate action.** Let $\Omega \subseteq \mathbb{R}^2$ and
$I \subseteq \mathbb{R}$ be any sets, for instance a bounded planar region and a finite time
interval, and let $U$ be the interior of $\Omega \times I$ in $\mathbb{R}^2 \times \mathbb{R}$.
Let $\alpha, \beta \in \mathbb{R}$ and $u, f : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}$,
written $u(x, t)$ and $f(x, t)$, with $u$ infinitely differentiable on $U$ and $f$ continuous on
$U$. For $w : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}$ let $w_t$ be the partial derivative
in $t$, $(w_{x_i x_j})$ the Hessian matrix of $x \mapsto w(x, t)$ and
$\Delta w = w_{x_1 x_1} + w_{x_2 x_2}$ its trace, a derivative that does not exist being taken to
be $0$, and let

$$S[w] = \frac12 \int_I \int_\Omega \Big(w_t^2 - \alpha \sum_{i,j=1}^2 w_{x_i x_j}^2 - \beta
(\Delta w)^2 + 2 f w\Big)\,dx\,dt,$$

the sum running over ordered pairs $(i, j)$. Suppose that the integrand of $S[u]$ is integrable
on $\Omega \times I$, and that for every infinitely differentiable
$\varphi : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}$ whose support has compact closure
contained in $U$, the function $\varepsilon \mapsto S[u + \varepsilon \varphi]$ has derivative
$0$ at $\varepsilon = 0$. Then $u_{tt} + (\alpha + \beta)\,\Delta^2 u = f$ at every point of $U$,
where $\Delta^2 u = \Delta(\Delta u)$.

Source: [V. Ivrii, *Partial Differential Equations* (§10.5.2, Example 10.5.6, (10.5.35) and
(10.5.36), p. 322; §10.4.5, (10.4.31), p. 316) (not read; unverified)][ivrii2021pde]. -/
theorem plate_equation_of_stationary_action {Ω : Set (Fin 2 → ℝ)} {I : Set ℝ} {α β : ℝ}
    {u f : (Fin 2 → ℝ) → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (interior (Ω ×ˢ I)))
    (hf : ContinuousOn (Function.uncurry f) (interior (Ω ×ˢ I)))
    (hint : IntegrableOn (fun p : X => actionDensity α β f u p.1 p.2) (Ω ×ˢ I))
    (hstat : ∀ φ : (Fin 2 → ℝ) → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) →
      HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ interior (Ω ×ˢ I) →
      HasDerivAt (fun ε : ℝ => action α β f Ω I (u + ε • φ)) 0 0) :
    ∀ x t, ((x, t) : X) ∈ interior (Ω ×ˢ I) →
      deriv (fun s => deriv (fun r => u x r) s) t +
        (α + β) * (hessianMatrix (fun y => (hessianMatrix (fun z => u z t) y).trace) x).trace =
      f x t := by
  set U := interior (Ω ×ˢ I) with hUdef
  have hU : IsOpen U := isOpen_interior
  have hUsub : U ⊆ Ω ×ˢ I := interior_subset
  set W := Function.uncurry u with hWdef
  set r : X → ℝ := fun p => -fderiv ℝ (fun q => fderiv ℝ W q tm) p tm -
    (α + β) * (Lap (Lap W)) p + Function.uncurry f p with hr
  have hrc : ContinuousOn r U :=
    (((((hu.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
      (contDiffOn_const (c := tm))).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
        (contDiffOn_const (c := tm))).continuousOn.neg.sub
      (continuousOn_const.mul (contDiffOn_lap (contDiffOn_lap hu hU) hU).continuousOn)).add hf
  -- the first variation in every test direction is `∫ φ r`, and it vanishes
  have hkey : ∀ Φ : X → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ U →
      ∫ p, Φ p • r p = 0 := by
    intro Φ hΦ hΦc hΦU
    set φ := Function.curry Φ with hφdef
    have hφΦ : Function.uncurry φ = Φ := Function.uncurry_curry Φ
    have hφ : ContDiff ℝ ∞ (Function.uncurry φ) := hφΦ ▸ hΦ
    have hφc : HasCompactSupport (Function.uncurry φ) := hφΦ ▸ hΦc
    have hφU : tsupport (Function.uncurry φ) ⊆ U := hφΦ ▸ hΦU
    have hexp := action_add_smul hU hUsub hu hf hφ hφc hφU hint
    set c₁ := ∫ p : X, (deriv (fun s => u p.1 s) p.2 * deriv (fun s => φ p.1 s) p.2
        - α * ∑ i, ∑ j, hessianMatrix (fun y => u y p.2) p.1 i j *
          hessianMatrix (fun y => φ y p.2) p.1 i j
        - β * (hessianMatrix (fun y => u y p.2) p.1).trace *
          (hessianMatrix (fun y => φ y p.2) p.1).trace
        + f p.1 p.2 * φ p.1 p.2) with hc₁
    set c₂ := (1 / 2) * ∫ p in Ω ×ˢ I, (deriv (fun s => φ p.1 s) p.2 ^ 2
        - α * ∑ i, ∑ j, hessianMatrix (fun y => φ y p.2) p.1 i j ^ 2
        - β * (hessianMatrix (fun y => φ y p.2) p.1).trace ^ 2) with hc₂
    have hderiv : HasDerivAt (fun ε : ℝ => action α β f Ω I (u + ε • φ)) c₁ 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add (action α β f Ω I u)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂)
      convert h using 1
      · funext ε
        rw [hexp ε]
        simp
      · norm_num
    have hc₁0 : c₁ = 0 := hderiv.unique (hstat φ hφ hφc hφU)
    have hint1 : c₁ = ∫ p, r p * Φ p := by
      rw [hc₁]
      have e : ∀ p : X, deriv (fun s => u p.1 s) p.2 * deriv (fun s => φ p.1 s) p.2
          - α * ∑ i, ∑ j, hessianMatrix (fun y => u y p.2) p.1 i j *
            hessianMatrix (fun y => φ y p.2) p.1 i j
          - β * (hessianMatrix (fun y => u y p.2) p.1).trace *
            (hessianMatrix (fun y => φ y p.2) p.1).trace
          + f p.1 p.2 * φ p.1 p.2 =
          fderiv ℝ W p tm * fderiv ℝ Φ p tm
          - α * ∑ i : Fin 2, ∑ j : Fin 2,
            fderiv ℝ (fun q => fderiv ℝ W q (sp j)) p (sp i) *
              fderiv ℝ (fun q => fderiv ℝ Φ q (sp j)) p (sp i)
          - β * ∑ k : Fin 2, (Lap W) p * fderiv ℝ (fun q => fderiv ℝ Φ q (sp k)) p (sp k)
          + Function.uncurry f p * Φ p := by
        intro p
        rw [← hφΦ]
        exact firstVariation_eq hU hu hφ hφU α β p
      simp_rw [e]
      exact integral_firstVariation hU hu hf hΦ hΦc hΦU α β
    simp_rw [smul_eq_mul, mul_comm (Φ _)]
    rw [← hint1, hc₁0]
  -- the fundamental lemma of the calculus of variations
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hrc.locallyIntegrableOn hU.measurableSet) hkey
  have hzero : EqOn r 0 U := by
    have h1 : r =ᵐ[volume.restrict U] 0 := by
      rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
      filter_upwards [hae] with p hp hpU using hp hpU
    exact Measure.eqOn_open_of_ae_eq h1 hU hrc continuousOn_const
  intro x t hp
  have h := hzero hp
  simp only [hr, Pi.zero_apply, Function.uncurry_apply_pair] at h
  rw [show deriv (fun s => deriv (fun r => u x r) s) t =
      fderiv ℝ (fun q => fderiv ℝ W q tm) (x, t) tm from deriv_deriv_slice_time_of_mem hu hU hp,
    show (hessianMatrix (fun y => (hessianMatrix (fun z => u z t) y).trace) x).trace =
      (Lap (Lap W)) (x, t) from bilaplacian_slice_of_mem hu hU hp]
  linarith

end Elasticity.VibratingPlate
