/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Probability.Diffusion.KolmogorovEquations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rossby–Ertel potential vorticity in a Boussinesq fluid

## i. Overview

In Cartesian coordinates `(x, y, z, t)`, the vertical force uses the buoyancy perturbation `b`.
The scalar that the flow transports is instead the total buoyancy `B(z) + b`.
The Coriolis parameter varies with the northward coordinate `y`.

## ii. Key results

`PotentialVorticity.ertel` gives the local conservation law in buoyancy units.

## iii. Table of contents

- A. Material derivative and absolute vorticity
- B. Transport on an open region

## iv. References

The statement of `ertel` gives the locators for Wagner and Young and for Haynes.
The coordinate derivative is `MathlibExt.Probability.FokkerPlanck.pderiv`.
-/

@[expose] public noncomputable section

open Filter Topology MathlibExt.Probability.FokkerPlanck

namespace PotentialVorticity

/-! ## A. Material derivative and absolute vorticity -/

/-- Space-time with east, north, upward and time coordinates, in that order. -/
abbrev X := Fin 4 → ℝ

/-- A real scalar field on space-time. -/
abbrev F := X → ℝ

/-- Material derivative of `g` for velocity components `(u, v, w)`. -/
def D (u v w g : F) (x : X) : ℝ :=
  pderiv 3 g x + u x * pderiv 0 g x + v x * pderiv 1 g x + w x * pderiv 2 g x

/-- Eastward component of the curl of `(u, v, w)`. -/
def curlX (v w : F) : F := pderiv 1 w - pderiv 2 v

/-- Northward component of the curl of `(u, v, w)`. -/
def curlY (u w : F) : F := pderiv 2 u - pderiv 0 w

/-- Vertical component of absolute vorticity, including the Coriolis parameter `f`. -/
def curlZ (u v f : F) : F := pderiv 0 v - pderiv 1 u + f

/-- Absolute vorticity dotted with the spatial gradient of total buoyancy `θ`. -/
def q (u v w f θ : F) : F :=
  curlX v w * pderiv 0 θ + curlY u w * pderiv 1 θ + curlZ u v f * pderiv 2 θ

/-- Coriolis parameter on the beta plane, with northward slope `β`. -/
def lat (f₀ β : ℝ) (x : X) : ℝ := f₀ + β * x 1

/-- The reference buoyancy depends only on height. -/
def reference (B : ℝ → ℝ) (x : X) : ℝ := B (x 2)

/-! ## B. Transport on an open region -/

variable {x : X} {u v w g h : F}

private lemma D_add (u v w : F) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    D u v w (g + h) x = D u v w g x + D u v w h x := by
  simp only [D, pderiv, (hg.hasFDerivAt.add hh.hasFDerivAt).fderiv, add_apply]
  ring

private lemma D_sub (u v w : F) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    D u v w (g - h) x = D u v w g x - D u v w h x := by
  simp only [D, pderiv, (hg.hasFDerivAt.sub hh.hasFDerivAt).fderiv, sub_apply]
  ring

private lemma D_mul (u v w : F) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    D u v w (g * h) x = g x * D u v w h x + h x * D u v w g x := by
  simp only [D, pderiv, (hg.hasFDerivAt.mul hh.hasFDerivAt).fderiv, add_apply,
    smul_apply, smul_eq_mul]
  ring

private lemma differentiable_partial (hg : ContDiffAt ℝ 2 g x) (i : Fin 4) :
    DifferentiableAt ℝ (pderiv i g) x :=
  ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

private lemma mixed (hg : ContDiffAt ℝ 2 g x) (i j : Fin 4) :
    pderiv i (pderiv j g) x = pderiv j (pderiv i g) x := by
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have eval (a b : Fin 4) : pderiv a (pderiv b g) x =
      fderiv ℝ (fderiv ℝ g) x (Pi.single a 1) (Pi.single b 1) := by
    unfold pderiv
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b 1) x)).fderiv]
    simp
  rw [eval, eval]
  exact (hg.isSymmSndFDerivAt (by simp)).eq _ _

-- Differentiate the local law before evaluating it at the point of interest.
private lemma D_partial (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) (hg : ContDiffAt ℝ 2 g x) {r : F}
    (law : D u v w g =ᶠ[𝓝 x] r) (i : Fin 4) :
    D u v w (pderiv i g) x = pderiv i r x -
      (pderiv i u x * pderiv 0 g x + pderiv i v x * pderiv 1 g x +
        pderiv i w x * pderiv 2 g x) := by
  have eq : pderiv i r x = pderiv i (D u v w g) x := by
    unfold pderiv
    rw [law.fderiv_eq]
  have dg := differentiable_partial hg
  have hx := (dg 3).fun_add (hu.fun_mul (dg 0))
  have hy := hx.fun_add (hv.fun_mul (dg 1))
  rw [eq]
  unfold D
  rw [pderiv_add hy (hw.fun_mul (dg 2)), pderiv_add hx (hv.fun_mul (dg 1)),
    pderiv_add (dg 3) (hu.fun_mul (dg 0)), pderiv_mul hu (dg 0), pderiv_mul hv (dg 1),
    pderiv_mul hw (dg 2), mixed hg 3 i, mixed hg 0 i, mixed hg 1 i, mixed hg 2 i]
  ring

private lemma partial_lat (f₀ β : ℝ) (i : Fin 4) (x : X) :
    pderiv i (lat f₀ β) x = if i = 1 then β else 0 := by
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x
  have hf := (hasFDerivAt_const f₀ x).fun_add ((hasFDerivAt_const β x).fun_mul hy)
  rw [pderiv, show fderiv ℝ (lat f₀ β) x = _ from hf.fderiv]
  simp [Pi.single_apply, eq_comm]

private lemma partial_reference {B : ℝ → ℝ} (hB : DifferentiableAt ℝ B (x 2)) (i : Fin 4) :
    pderiv i (reference B) x = if i = 2 then deriv B (x 2) else 0 := by
  have hz := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x
  have hr := hB.hasDerivAt.hasFDerivAt.comp (f := fun y : X => y 2) x hz
  rw [pderiv, show fderiv ℝ (reference B) x = _ from hr.fderiv]
  simp [Pi.single_apply, eq_comm, ContinuousLinearMap.toSpanSingleton_apply]

/-- **Rossby–Ertel conservation with Boussinesq buoyancy.** On an open space-time region `Ω`,
let the velocity `(u, v, w)`, kinematic pressure perturbation `p` and buoyancy perturbation `b`
be jointly `C²`. Let the reference buoyancy `B` be `C²` at every height in the region, with
`N² = B′ > 0`. The positivity assumption `_pos` describes stable stratification but the identity
does not require the sign. The Coriolis parameter is `f = f₀ + β y` for arbitrary real `f₀, β`.

Assume the inviscid, unforced momentum balances `D u = f v − pₓ`, `D v = −f u − pᵧ` and
`D w = b − p_z`, incompressibility and the adiabatic equation `D b + N² w = 0` throughout `Ω`.
At each point of `Ω` the material derivative of `(curl (u,v,w) + f e_z) · ∇(B(z) + b)` is zero.
Derived here for arbitrary open `Ω`, including an open spatial region times an open time interval.

Here `q` denotes Wagner and Young's `Π`, not their available potential vorticity. In the
notation of Haynes, the buoyancy convention gives `q = −g P` with `g` the magnitude of gravity.

Source: G. L. Wagner and W. R. Young, [*Available potential vorticity and wave-averaged
quasi-geostrophic flow*](https://www-pord.ucsd.edu/wryoung/reprintPDFs/APV1.pdf),
J. Fluid Mech. 785 (2015), §2, pp. 403–404, (2.1)–(2.9) and the line following (2.9)
(not read; unverified).

Source: [P. H. Haynes, *Fluid Dynamics of Climate (PHH part)* (Cambridge Part III,
27 November 2020, §8.1, p. 2, (8.2)–(8.3), and §9.3, pp. 7–8,
first formula for P)][haynes2020climate] (not read; unverified). -/
theorem ertel (Ω : Set X) (ho : IsOpen Ω) (f₀ β : ℝ) (u v w p b : F) (B : ℝ → ℝ)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω) (hw : ContDiffOn ℝ 2 w Ω)
    (hp : ContDiffOn ℝ 2 p Ω) (hb : ContDiffOn ℝ 2 b Ω)
    (hB : ∀ y ∈ Ω, ContDiffAt ℝ 2 B (y 2)) (_pos : ∀ y ∈ Ω, 0 < deriv B (y 2))
    (hx : x ∈ Ω)
    (east : ∀ y ∈ Ω, D u v w u y = lat f₀ β y * v y - pderiv 0 p y)
    (north : ∀ y ∈ Ω, D u v w v y = 0 - lat f₀ β y * u y - pderiv 1 p y)
    (up : ∀ y ∈ Ω, D u v w w y = b y - pderiv 2 p y)
    (div : ∀ y ∈ Ω, pderiv 0 u y + pderiv 1 v y + pderiv 2 w y = 0)
    (heat : ∀ y ∈ Ω, D u v w b y + deriv B (y 2) * w y = 0) :
    D u v w (q u v w (lat f₀ β) (reference B + b)) x = 0 := by
  have nh := ho.mem_nhds hx
  have cu := hu.contDiffAt nh
  have cv := hv.contDiffAt nh
  have cw := hw.contDiffAt nh
  have cp := hp.contDiffAt nh
  have cb := hb.contDiffAt nh
  have du := cu.differentiableAt (by norm_num)
  have dv := cv.differentiableAt (by norm_num)
  have dw := cw.differentiableAt (by norm_num)
  have db := cb.differentiableAt (by norm_num)
  have df : DifferentiableAt ℝ (lat f₀ β) x := by unfold lat; fun_prop
  have cr (y : X) (hy : y ∈ Ω) : ContDiffAt ℝ 2 (reference B) y :=
    (hB y hy).comp (f := fun z : X => z 2) y (contDiffAt_apply ℝ _ 2 y)
  let θ := reference B + b
  have ct : ContDiffAt ℝ 2 θ x := (cr x hx).add cb
  -- The perturbation's source cancels the vertical advection of the reference profile.
  have ht : D u v w θ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [nh] with y hy
    have dby := (hb.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
    have dr := partial_reference (x := y) ((hB y hy).differentiableAt (by norm_num))
    unfold θ
    rw [D_add _ _ _ ((cr y hy).differentiableAt (by norm_num)) dby, D]
    norm_num [dr]
    rw [mul_comm, add_comm, heat y hy]
  have he : D u v w u =ᶠ[𝓝 x] fun y => lat f₀ β y * v y - pderiv 0 p y :=
    Filter.eventually_of_mem nh east
  have hn : D u v w v =ᶠ[𝓝 x] fun y => 0 - lat f₀ β y * u y - pderiv 1 p y :=
    Filter.eventually_of_mem nh north
  have hz : D u v w w =ᶠ[𝓝 x] fun y => b y - pderiv 2 p y :=
    Filter.eventually_of_mem nh up
  have dz (i : Fin 4) : pderiv i (fun _ => 0) x = 0 := by simp [pderiv]
  have dθ (i : Fin 4) (hi : i ≠ 2) : pderiv i θ x = pderiv i b x := by
    have dr := partial_reference (x := x) ((hB x hx).differentiableAt (by norm_num))
    change pderiv i (fun y => reference B y + b y) x = _
    rw [pderiv_add ((cr x hx).differentiableAt (by norm_num)) db, dr, ite_eq_right hi, zero_add]
  have cx := (differentiable_partial cw 1).sub (differentiable_partial cv 2)
  have cy := (differentiable_partial cu 2).sub (differentiable_partial cw 0)
  have cz := (differentiable_partial cv 0).sub (differentiable_partial cu 1)
  have dt := differentiable_partial ct
  change D u v w (q u v w (lat f₀ β) θ) x = 0
  unfold q curlX curlY curlZ
  rw [D_add _ _ _ ((cx.mul (dt 0)).add (cy.mul (dt 1))) ((cz.add df).mul (dt 2)),
    D_add _ _ _ (cx.mul (dt 0)) (cy.mul (dt 1)), D_mul _ _ _ cx (dt 0),
    D_mul _ _ _ cy (dt 1), D_mul _ _ _ (cz.add df) (dt 2),
    D_sub _ _ _ (differentiable_partial cw 1) (differentiable_partial cv 2),
    D_sub _ _ _ (differentiable_partial cu 2) (differentiable_partial cw 0), D_add _ _ _ cz df,
    D_sub _ _ _ (differentiable_partial cv 0) (differentiable_partial cu 1)]
  -- The y derivative of f v contributes −β v to the curl, offset by D f = β v.
  have rot : D u v w (lat f₀ β) x = v x * β := by norm_num [D, partial_lat]
  have zero : DifferentiableAt ℝ (fun _ : X => (0 : ℝ)) x := differentiableAt_const _
  have dp := differentiable_partial cp
  simp only [D_partial du dv dw cu he, D_partial du dv dw cv hn, D_partial du dv dw cw hz,
    D_partial du dv dw ct ht, dz, pderiv_sub db (dp 2), pderiv_sub (df.fun_mul dv) (dp 0),
    pderiv_sub (zero.fun_sub (df.fun_mul du)) (dp 1), pderiv_sub zero (df.fun_mul du),
    pderiv_mul df du, pderiv_mul df dv, Pi.add_apply, Pi.sub_apply, rot]
  -- Mixed pressure derivatives cancel in pairs. The remaining buoyancy terms use θₓ and θᵧ.
  rw [mixed cp 2 1, mixed cp 2 0, mixed cp 1 0]
  have incompressible : pderiv 2 w x = -(pderiv 0 u x + pderiv 1 v x) :=
    eq_neg_of_add_eq_zero_right (div x hx)
  norm_num [partial_lat, dθ 0 (by decide), dθ 1 (by decide), incompressible]
  ring

end PotentialVorticity
