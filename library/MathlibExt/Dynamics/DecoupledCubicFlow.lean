/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MathlibExt.Dynamics.PoincareBendixson
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# The decoupled cubic flow in the plane

The first coordinate uses a denominator whose square is positive for all forward times.
It stays positive for negative times too when the initial point lies in the closed strip
between the two lines `x = ±1`. Reversing time gives uniqueness there from forward uniqueness
for the negated vector field.
-/

open Set
open MathlibExt.Analysis.ODE (eqOn_Ici_of_isIntegralCurveOn)
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane)

namespace MathlibExt.Dynamics

/-- **Decoupled cubic flow in the plane.** For the system `x′ = x(1 − x²)`, `y′ = −y` with
initial point `(a,b)` at time zero, define the position at time `t` by

$$
\Phi(t,(a,b)) = \left(\frac{a}{\sqrt{a^2+(1-a^2)e^{-2t}}},\ b e^{-t}\right).
$$

The solution interpretation applies for `t ≥ 0` and also for all real times when `|a| ≤ 1`.
Outside these domains the formula merely supplies a value of the total Lean function.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §8.1, p. 229, (8.3))][teschl2012ode] gives the system. The explicit
solution formula is derived here. -/
@[expose] public noncomputable def decoupledCubicFlow (t : ℝ) (p : Plane) : Plane :=
  !₂[p 0 / Real.sqrt (p 0 ^ 2 + (1 - p 0 ^ 2) * Real.exp (-2 * t)), p 1 * Real.exp (-t)]

private theorem hasDerivAt_cubicCoordinate (a t : ℝ) (ht : 0 ≤ t ∨ |a| ≤ 1) :
    let x := fun s : ℝ => a / Real.sqrt (a ^ 2 + (1 - a ^ 2) * Real.exp (-2 * s))
    HasDerivAt x (x t * (1 - x t ^ 2)) t := by
  let d := fun s : ℝ => a ^ 2 + (1 - a ^ 2) * Real.exp (-2 * s)
  have hd : 0 < d t := by
    dsimp only [d]
    rcases ht with ht | ha
    · have h : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith only [Real.exp_pos (-2 * t), mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h)]
    · rcases ((sq_le_one_iff_abs_le_one a).mpr ha).lt_or_eq with ha' | ha'
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a)
          (mul_pos (sub_pos.mpr ha') (Real.exp_pos _))
      · simp [ha']
  have hd' : HasDerivAt d (-2 * (d t - a ^ 2)) t := by
    convert ((((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).const_mul
      (1 - a ^ 2)).const_add (a ^ 2) using 1
    dsimp only [d]
    ring
  have hs := (Real.sqrt_pos.2 hd).ne'
  have hr : HasDerivAt (fun s => Real.sqrt (d s))
      ((a ^ 2 - Real.sqrt (d t) ^ 2) / Real.sqrt (d t)) t := by
    convert hd'.sqrt hd.ne' using 1
    rw [Real.sq_sqrt hd.le]
    field_simp
    ring
  change HasDerivAt (fun s => a / Real.sqrt (d s))
    (a / Real.sqrt (d t) * (1 - (a / Real.sqrt (d t)) ^ 2)) t
  convert (hasDerivAt_const t a).fun_div hr hs using 1
  field_simp
  ring

/-- **Existence and uniqueness for the decoupled cubic flow.** For any initial point
`p = (a,b)` in the Euclidean plane, the curve `γ(t) = Φ(t,p)` given by
`decoupledCubicFlow` starts at `p` at time zero and solves `x′ = x(1 − x²)`, `y′ = −y` on
`[0,∞)`, with a right derivative at zero. Every solution there with that initial point
agrees with `γ` throughout the half-line. If `|a| ≤ 1`, the same curve is the unique
solution on the entire real line.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's
preliminary version, §8.1, p. 229, (8.3))][teschl2012ode] gives the system. The assertions
about existence intervals and uniqueness are derived here. -/
public theorem decoupledCubicFlow_unique (p : Plane) :
    let F : Plane → Plane := fun q => !₂[q 0 * (1 - q 0 ^ 2), -q 1]
    let γ := fun t => decoupledCubicFlow t p
    γ 0 = p ∧ IsIntegralCurveOn γ (fun _ => F) (Ici 0) ∧
      (∀ z : ℝ → Plane, z 0 = p → IsIntegralCurveOn z (fun _ => F) (Ici 0) →
        EqOn z γ (Ici 0)) ∧
      (|p 0| ≤ 1 → IsIntegralCurve γ (fun _ => F) ∧
        ∀ z : ℝ → Plane, z 0 = p → IsIntegralCurve z (fun _ => F) → z = γ) := by
  intro F γ
  have hzero : γ 0 = p := by
    rw [PiLp.ext_iff, Fin.forall_fin_two]
    simp [γ, decoupledCubicFlow]
  have hderiv (t : ℝ) (ht : 0 ≤ t ∨ |p 0| ≤ 1) : HasDerivAt γ (F (γ t)) t := by
    have hy : HasDerivAt (fun s => p 1 * Real.exp (-s)) (-(p 1 * Real.exp (-t))) t := by
      have hn : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
      simpa only [mul_neg, mul_one] using hn.exp.const_mul (p 1)
    have h : HasDerivAt (fun s => (γ s).ofLp) (F (γ t)).ofLp t := by
      rw [hasDerivAt_pi, Fin.forall_fin_two]
      exact ⟨hasDerivAt_cubicCoordinate (p 0) t ht, hy⟩
    exact (PiLp.hasFDerivAt_toLp 2 (γ t).ofLp).comp_hasDerivAt t h
  have hF : ContDiff ℝ 1 F := by
    rw [contDiff_piLp 2, Fin.forall_fin_two]
    constructor
    · change ContDiff ℝ 1 (fun q : Plane => q 0 * (1 - q 0 ^ 2))
      fun_prop
    · change ContDiff ℝ 1 (fun q : Plane => -q 1)
      fun_prop
  have hf : IsIntegralCurveOn γ (fun _ => F) (Ici 0) :=
    fun t ht => (hderiv t (.inl ht)).hasDerivWithinAt
  have hu (z : ℝ → Plane) (hz : z 0 = p) (h : IsIntegralCurveOn z (fun _ => F) (Ici 0)) :
      EqOn z γ (Ici 0) :=
    eqOn_Ici_of_isIntegralCurveOn hF.locallyLipschitz h hf (hz.trans hzero.symm)
  refine ⟨hzero, hf, hu, fun ha => ?_⟩
  have hall : IsIntegralCurve γ (fun _ => F) := fun t => hderiv t (.inr ha)
  refine ⟨hall, fun z hz h => ?_⟩
  funext t
  rcases le_total 0 t with ht | ht
  · exact hu z hz (h.isIntegralCurveOn _) ht
  · have rev {u : ℝ → Plane} (h : IsIntegralCurve u (fun _ => F)) :
        IsIntegralCurve (fun s => u (-s)) (fun _ q => -F q) := by
      intro s
      simpa only [Function.comp_def, mul_neg_one, neg_one_smul, Pi.neg_apply] using
        h.comp_mul (-1) s
    have hr := eqOn_Ici_of_isIntegralCurveOn hF.neg.locallyLipschitz (a := 0)
      ((rev h).isIntegralCurveOn _) ((rev hall).isIntegralCurveOn _)
      (by simpa only [neg_zero] using hz.trans hzero.symm)
    simpa only [neg_neg] using hr (show -t ∈ Ici (0 : ℝ) from neg_nonneg.mpr ht)

end MathlibExt.Dynamics
