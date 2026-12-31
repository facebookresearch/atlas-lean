/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Spin–orbit dynamics under constant torque and linear drag

The averaged equation has a unique global solution with an exact energy balance.

## i. Overview

Work on the unwrapped real angle. The averaged pendulum has a globally
Lipschitz vector field. Including the constant torque in the potential
leaves linear drag as the only contribution to mechanical energy loss.

## ii. Key results

* `EarthScience.SpinOrbit.existsUnique_state` gives the global initial-value solution.
* `EarthScience.SpinOrbit.energy_hasDerivAt` gives the exact dissipation rate.

## iii. Table of contents

* A. Global dynamics
* B. Mechanical energy

## iv. References

* ATLAS, *Goldreich–Peale spin–orbit resonance capture probability theorem*,
  averaged equation and crossing conditions. The conclusions here are derived
  directly from that model.
-/

namespace EarthScience.SpinOrbit

open Real

/-! ## A. Global dynamics -/

/-- Global solutions to the averaged equation. The angular velocity is
measured relative to the resonance, and time runs over the whole real line. -/
@[expose] public def Solves (ω a b : ℝ) (γ w : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt γ (w t) t) ∧
    ∀ t, HasDerivAt w (-(ω ^ 2 / 2) * sin (2 * γ t) - a - b * w t) t

/-- The offset $\delta$ is captured when every global solution starting at
$-\pi/2$ with velocity $\sqrt{2\delta}$ has bounded angle in forward time. This gives
initial kinetic energy $\delta$ for $\delta>0$ and zero velocity for $\delta\le 0$. -/
@[expose] public def IsCapturedAt (ω a b δ : ℝ) : Prop :=
  ∀ γ w : ℝ → ℝ, γ 0 = -(π / 2) → w 0 = √(2 * δ) →
    (∀ t, HasDerivAt γ (w t) t) →
    (∀ t, HasDerivAt w (-(ω ^ 2 / 2) * sin (2 * γ t) - a - b * w t) t) →
    ∃ B, ∀ t ≥ 0, |γ t| ≤ B

/-- The spin–orbit field on the plane of real angle and angular velocity. -/
@[expose] public noncomputable def field (ω a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -(ω ^ 2 / 2) * sin (2 * p.1) - a - b * p.2)

private lemma field_lipschitz (ω a b : ℝ) : ∃ K, LipschitzWith K (field ω a b) := by
  have scale (c : ℝ) : ∃ K, LipschitzWith K (fun x : ℝ => c * x) :=
    ⟨_, (c • ContinuousLinearMap.id ℝ ℝ).lipschitzWith⟩
  obtain ⟨_, h₂⟩ := scale 2
  obtain ⟨_, hω⟩ := scale (-(ω ^ 2 / 2))
  obtain ⟨_, hb⟩ := scale b
  have h₁ : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) := LipschitzWith.prod_fst
  have hv : LipschitzWith 1 (Prod.snd : ℝ × ℝ → ℝ) := LipschitzWith.prod_snd
  have hs := hω.comp (lipschitzWith_sin.comp (h₂.comp h₁))
  exact ⟨_, hv.prodMk ((hs.sub (LipschitzWith.const a)).sub (hb.comp hv))⟩

/-- For any real parameters and any initial data there is exactly one
global trajectory of the averaged spin–orbit equation. -/
public lemma existsUnique_state (ω a b t₀ : ℝ) (p : ℝ × ℝ) :
    ∃! x : ℝ → ℝ × ℝ, x t₀ = p ∧ ∀ t, HasDerivAt x (field ω a b (x t)) t := by
  obtain ⟨K, hK⟩ := field_lipschitz ω a b
  exact MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ => field ω a b) t₀ p K (hK.continuous.comp continuous_snd) (fun _ => hK)

/-- Every prescribed angle and angular velocity give a solution on all real times. -/
public lemma exists_solution (ω a b t₀ x₀ v₀ : ℝ) :
    ∃ γ w, γ t₀ = x₀ ∧ w t₀ = v₀ ∧ Solves ω a b γ w := by
  obtain ⟨x, ⟨h₀, hx⟩, _⟩ := existsUnique_state ω a b t₀ (x₀, v₀)
  refine ⟨fun t => (x t).1, fun t => (x t).2, congrArg Prod.fst h₀, congrArg Prod.snd h₀,
    fun t => ?_, fun t => ?_⟩
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx t)
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx t)

/-- Two trajectories agreeing in both coordinates at one time agree everywhere. -/
public lemma Solves.unique {ω a b t₀ : ℝ} {γ w η u : ℝ → ℝ}
    (h : Solves ω a b γ w) (k : Solves ω a b η u)
    (hγ : γ t₀ = η t₀) (hw : w t₀ = u t₀) : γ = η ∧ w = u := by
  have he : (fun t => (γ t, w t)) = (fun t => (η t, u t)) :=
    (existsUnique_state ω a b t₀ (η t₀, u t₀)).unique
      ⟨Prod.ext hγ hw, fun t => (h.1 t).prodMk (h.2 t)⟩
      ⟨rfl, fun t => (k.1 t).prodMk (k.2 t)⟩
  exact ⟨funext fun t => congrArg Prod.fst (congrFun he t),
    funext fun t => congrArg Prod.snd (congrFun he t)⟩

/-! ## B. Mechanical energy -/

/-- The potential includes the linear term from the constant opposing torque. -/
@[expose] public noncomputable def energy (ω a x v : ℝ) : ℝ :=
  v ^ 2 / 2 - ω ^ 2 / 4 * cos (2 * x) + a * x

/-- The instantaneous rate of change of mechanical energy is minus the
linear drag coefficient times the square of the angular velocity. -/
public lemma energy_hasDerivAt {ω a b : ℝ} {γ w : ℝ → ℝ}
    (h : Solves ω a b γ w) (t : ℝ) :
    HasDerivAt (fun s => energy ω a (γ s) (w s)) (-b * w t ^ 2) t := by
  have hkin := ((h.2 t).pow 2).div_const 2
  have hpot := ((h.1 t).const_mul 2).cos.const_mul (ω ^ 2 / 4)
  refine ((hkin.fun_sub hpot).fun_add ((h.1 t).const_mul a)).congr_deriv ?_
  ring

/-- For nonnegative drag, the tilted mechanical energy never increases. -/
public lemma energy_antitone {ω a b : ℝ} {γ w : ℝ → ℝ}
    (h : Solves ω a b γ w) (hb : 0 ≤ b) :
    Antitone (fun t => energy ω a (γ t) (w t)) := by
  apply antitone_of_deriv_nonpos (fun t => (energy_hasDerivAt h t).differentiableAt)
  intro t
  rw [(energy_hasDerivAt h t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg _)

/-- With no drag, the tilted energy is conserved even under constant torque. -/
public lemma energy_conserved {ω a : ℝ} {γ w : ℝ → ℝ}
    (h : Solves ω a 0 γ w) (s t : ℝ) :
    energy ω a (γ s) (w s) = energy ω a (γ t) (w t) := by
  apply is_const_of_deriv_eq_zero (f := fun u => energy ω a (γ u) (w u))
    (fun u => (energy_hasDerivAt h u).differentiableAt) _ s t
  intro u
  rw [(energy_hasDerivAt h u).deriv]
  ring

end EarthScience.SpinOrbit
