/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weber's transformation of the Lagrangian momentum equation

The velocity pulled back to the particle labels differs from its initial value by a gradient.

## i. Overview

A particle with label $a$ starts at $a$ and has position $X(a,t)$. Write $V=\partial_t X$
and $F=D_aX$. Pressure $p$ and the body-force potential per unit mass $\Phi$ are evaluated on
the particle. The body force is minus the spatial gradient of the potential.

Choose the pressure interval and the primitive $h$ of the reciprocal density separately on
each connected component of the label domain. The scalar $\chi$ integrates
$h(p)+\Phi-\lVert V\rVert^2/2$ from zero to $t$, with the orientation of the interval.
Testing against every label direction $w$ expresses the entire vector equation
$F^{\mathsf T} V=V(a,0)-\nabla_a\chi$, not just its projection along the velocity.

## ii. Key results

- `FluidDynamics.MaterialMotion.chi` is the integrated scalar potential.
- `FluidDynamics.MaterialMotion.weber` proves its label differentiability and Weber's identity.

## iii. Table of contents

- A. Derivatives and potential in material coordinates
- B. The two slices and the pressure primitive
- C. Integration of the momentum equation

## iv. References

The reference for the transformation is given under `weber`.
-/

@[expose] public noncomputable section

namespace FluidDynamics.MaterialMotion

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "State" => (Space × ℝ)

/-! ## A. Derivatives and potential in material coordinates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Label derivative in direction `w` at fixed time. The joint derivative `fderiv` is zero
by convention at points of nondifferentiability. -/
def da (f : State → E) (x : State) (w : Space) : E := fderiv ℝ f x (w, 0)

/-- Time derivative at fixed label. As in `da`, the joint derivative is taken to be zero
where it does not exist. -/
def dt (f : State → E) (x : State) : E := fderiv ℝ f x (0, 1)

/-- The pressure primitive plus the body-force potential minus kinetic energy per unit mass,
evaluated along the motion `X` at the given label and time. -/
def integrand (X : State → Space) (p Φ : State → ℝ) (h : ℝ → ℝ) (x : State) : ℝ :=
  h (p x) + Φ x - (2 : ℝ)⁻¹ * ‖dt X x‖ ^ 2

/-- Weber's scalar potential at label `a` and time `t`. The integral is oriented, also for
`t < 0`. The regularity assumptions in `weber` ensure integrability. -/
def chi (X : State → Space) (p Φ : State → ℝ) (h : ℝ → ℝ) (t : ℝ) (a : Space) : ℝ :=
  ∫ s in (0 : ℝ)..t, integrand X p Φ h (a, s)

/-! ## B. The two slices and the pressure primitive -/

private lemma timeD {f : State → E} {a : Space} {t : ℝ} (hd : DifferentiableAt ℝ f (a, t)) :
    HasDerivAt (fun s => f (a, s)) (dt f (a, t)) t :=
  hd.hasFDerivAt.comp_hasDerivAt (f := fun s => (a, s)) t
    ((hasDerivAt_const t a).prodMk (hasDerivAt_id' t))

private lemma labelD {f : State → E} {a : Space} {t : ℝ} (hd : DifferentiableAt ℝ f (a, t)) :
    fderiv ℝ (fun y => f (y, t)) a =
      (fderiv ℝ f (a, t)).comp (ContinuousLinearMap.inl ℝ Space ℝ) :=
  (hd.hasFDerivAt.comp (f := fun y => (y, t)) a (hasFDerivAt_prodMk_left a t)).fderiv

private lemma interchange {X : State → Space} {x : State} (hx : ContDiffAt ℝ 2 X x) (w : Space) :
    dt (fun y => da X y w) x = da (dt X) x w := by
  have hd := (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold dt da
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hx.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (w, 0)

/-- The primitive's derivative is taken within `J`, even at an endpoint. The pressure field
maps a neighborhood of every state into `J`, so the composite has an ambient derivative. -/
private lemma pressure_primitive {D : Set State} (ho : IsOpen D) {J : Set ℝ}
    {p : State → ℝ} {R h : ℝ → ℝ} (cp : ContDiffOn ℝ 1 p D) (hp : MapsTo p D J)
    (rc : ContinuousOn R J) (rp : ∀ q ∈ J, 0 < R q)
    (prim : ∀ q ∈ J, HasDerivWithinAt h (1 / R q) J q) :
    ContDiffOn ℝ 1 (h ∘ p) D ∧
    ∀ x ∈ D, HasFDerivAt (h ∘ p) ((1 / R (p x)) • fderiv ℝ p x) x := by
  have dh (x) (hx : x ∈ D) : HasFDerivAt (h ∘ p) ((1 / R (p x)) • fderiv ℝ p x) x :=
    (prim _ (hp hx)).comp_hasFDerivAt x
      ((cp.differentiableOn_one x hx).differentiableAt (ho.mem_nhds hx)).hasFDerivAt
      ((ho.eventually_mem hx).mono fun _ hy => hp hy)
  refine ⟨?_, dh⟩
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) ho).mpr
  refine ⟨fun x hx => (dh x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact ((continuousOn_const.div (rc.comp cp.continuousOn hp) (fun _ hx => (rp _ (hp hx)).ne')).smul
    (cp.continuousOn_fderiv_of_isOpen ho le_rfl)).congr fun x hx => (dh x hx).fderiv

/-! ## C. Integration of the momentum equation -/

/-- The time derivative of the pulled-back velocity in direction `w` cancels the label
derivative of the potential integrand. -/
private lemma balance {X : State → Space} {p Φ : State → ℝ} {R h : ℝ → ℝ}
    {a : Space} {s : ℝ} (w : Space) (cx : ContDiffAt ℝ 2 X (a, s))
    (dh : HasFDerivAt (h ∘ p) ((1 / R (p (a, s))) • fderiv ℝ p (a, s)) (a, s))
    (df : DifferentiableAt ℝ Φ (a, s))
    (law : ⟪da X (a, s) w, dt (dt X) (a, s)⟫_ℝ =
      -da Φ (a, s) w - 1 / R (p (a, s)) * da p (a, s) w) :
    HasDerivAt (fun y => ⟪da X (a, y) w, dt X (a, y)⟫_ℝ)
      (-fderiv ℝ (fun z => integrand X p Φ h (z, s)) a w) s := by
  have dX := (cx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dV : DifferentiableAt ℝ (dt X) (a, s) := dX.clm_apply (differentiableAt_const _)
  have dA : DifferentiableAt ℝ (fun y => da X y w) (a, s) :=
    dX.clm_apply (differentiableAt_const _)
  have dF := (dh.add df.hasFDerivAt).sub (dV.hasFDerivAt.norm_sq.const_smul ((2 : ℝ)⁻¹))
  have de : fderiv ℝ (fun z => integrand X p Φ h (z, s)) a = _ :=
    (dF.comp (f := fun z => (z, s)) a (hasFDerivAt_prodMk_left a s)).fderiv
  apply ((timeD dA).inner ℝ (timeD dV)).congr_deriv
  rw [interchange cx, de, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  unfold da at law ⊢
  rw [law, real_inner_comm]
  ring

/-- **Weber's transformation.** Work on one open connected component `U` of the particle
labels and an open time interval `I` containing zero. The motion `X` is jointly $C^2$ with
$X(a,0)=a$. Pressure `p` and body-force potential `Φ` along the particles are jointly $C^1$.
On a pressure interval `J` containing every attained pressure on this component, density is a
continuous positive function `R` of pressure and `h` has derivative $1/R$ within `J`.

Write $F=D_aX$ and $V=\partial_t X$. If the Lagrangian momentum equation
$F^{\mathsf T}\partial_t V=-\nabla_a\Phi-\nabla_a p/R(p)$ holds in every direction, then the
oriented time integral `chi` of $h(p)+\Phi-\lVert V\rVert^2/2$ is differentiable in `a` and
$F^{\mathsf T}V=V(a,0)-\nabla_a\chi$ at every label and time, tested against every `w`.
The hypotheses `_hc` and `_int` record the component and pressure interval conventions;
once `h` is given on `J`, the proof does not use connectedness of `U` or `J`.

Source: [H. Lamb, *Hydrodynamics* (6th ed. (1932), Dover printing (1945), Art. 10 (1), p. 8;
Art. 13, pp. 12–13 (unnumbered equations); Art. 14 (1), p. 14; Art. 15 (1)–(3) and footnote,
pp. 14–15)][lamb1932hydrodynamics] (not read; unverified). -/
theorem weber {U : Set Space} {I : Set ℝ} (hu : IsOpen U) (_hc : IsPreconnected U)
    (hi : IsOpen I) (hi' : I.OrdConnected) (zero : 0 ∈ I)
    (X : State → Space) (p Φ : State → ℝ) (R h : ℝ → ℝ)
    (cx : ContDiffOn ℝ 2 X (U ×ˢ I)) (cp : ContDiffOn ℝ 1 p (U ×ˢ I))
    (cf : ContDiffOn ℝ 1 Φ (U ×ˢ I)) (init : ∀ a ∈ U, X (a, 0) = a)
    (J : Set ℝ) (_int : J.OrdConnected) (hp : MapsTo p (U ×ˢ I) J)
    (rc : ContinuousOn R J) (rp : ∀ q ∈ J, 0 < R q)
    (prim : ∀ q ∈ J, HasDerivWithinAt h (1 / R q) J q)
    (law : ∀ x ∈ U ×ˢ I, ∀ w, ⟪da X x w, dt (dt X) x⟫_ℝ =
      -da Φ x w - 1 / R (p x) * da p x w) :
    ∀ a ∈ U, ∀ t ∈ I, DifferentiableAt ℝ (chi X p Φ h t) a ∧
      ∀ w, ⟪da X (a, t) w, dt X (a, t)⟫_ℝ =
        ⟪w, dt X (a, 0)⟫_ℝ - fderiv ℝ (chi X p Φ h t) a w := by
  have op := hu.prod hi
  obtain ⟨ch, dh⟩ := pressure_primitive op cp hp rc rp prim
  have cV : ContDiffOn ℝ 1 (dt X) (U ×ˢ I) :=
    (cx.fderiv_of_isOpen op (m := 1) (by norm_num)).clm_apply contDiffOn_const
  let F := integrand X p Φ h
  have cF : ContDiffOn ℝ 1 F (U ×ˢ I) :=
    (ch.add cf).sub (contDiffOn_const.mul (cV.norm_sq (𝕜 := ℝ)))
  intro a ha t ht
  have seg := hi'.uIcc_subset zero ht
  have hχ : HasFDerivAt (chi X p Φ h t) (∫ s in (0 : ℝ)..t, fderiv ℝ (fun z => F (z, s)) a) a :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := fun z s => F (z, s))
      (hu.mem_nhds ha) (cF.mono (prod_mono Subset.rfl seg))
  have cL : ContinuousOn (fun s => fderiv ℝ (fun z => F (z, s)) a) (uIcc 0 t) :=
    (ContDiffOn.fderiv_left (f := fun z s => F (z, s)) (n := 0) hu cF).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨ha, seg hs⟩)
  refine ⟨hχ.differentiableAt, ?_⟩
  intro w
  have hz : da X (a, 0) w = w := by
    have he : (fun y => X (y, 0)) =ᶠ[𝓝 a] id := (hu.eventually_mem ha).mono fun y hy => init y hy
    have hX := labelD ((cx.differentiableOn (by norm_num) (a, 0) ⟨ha, zero⟩).differentiableAt
      (op.mem_nhds ⟨ha, zero⟩))
    rw [he.fderiv_eq, fderiv_id] at hX
    exact DFunLike.congr_fun hX.symm w
  have hd (s) (hs : s ∈ uIcc 0 t) : HasDerivAt (fun y => ⟪da X (a, y) w, dt X (a, y)⟫_ℝ)
      (-fderiv ℝ (fun z => F (z, s)) a w) s := by
    have hx : (a, s) ∈ U ×ˢ I := ⟨ha, seg hs⟩
    exact balance w (cx.contDiffAt (op.mem_nhds hx)) (dh _ hx)
      ((cf.differentiableOn_one _ hx).differentiableAt (op.mem_nhds hx)) (law _ hx w)
  have ci : ContinuousOn (fun s => -fderiv ℝ (fun z => F (z, s)) a w) (uIcc 0 t) :=
    (cL.clm_apply continuousOn_const).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ci.intervalIntegrable
  rw [intervalIntegral.integral_neg, hz] at hFTC
  rw [hχ.fderiv, ContinuousLinearMap.intervalIntegral_apply (μ := volume) cL.intervalIntegrable]
  exact (sub_eq_iff_eq_add'.mp hFTC.symm).trans (by simp [sub_eq_add_neg])

end FluidDynamics.MaterialMotion
