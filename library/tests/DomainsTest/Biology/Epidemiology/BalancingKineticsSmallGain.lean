/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.BalancingKineticsSmallGain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the balancing-kinetics dissipation inequality

* The SIR model is the balancing-kinetics network on the three-node ring with unit gains: infection
  transfers $S \to I$ and recovery $I \to R$, every other transfer is zero, the extra loss is
  $\theta_i(s) = \mu s$ and the recruitment enters through $\kappa_0$. The small-gain conditions
  hold, every weight is $1$, and the dissipation inequality bounds the derivative of $S + I + R$ by
  $B - \mu(S + I + R)$.
* The disease-free equilibrium $S = B/\mu$, $I = R = 0$ with constant recruitment solves the SIR
  model, and its total population has derivative $0$.
-/

namespace DomainsTest.Biology.Epidemiology.BalancingKineticsSmallGain

open Finset Domains.Biology.Epidemiology.BalancingKineticsSmallGain

/-- The SIR transfer rates on the ring `ZMod 3` (states `0 = S`, `1 = I`, `2 = R`): infection
consumes `S` toward `I`, recovery consumes `I` toward `R`. -/
noncomputable def sirRate (β γ : ℝ) (j i : ZMod 3) (x : ZMod 3 → ℝ) : ℝ :=
  if j = 1 ∧ i = 0 then β * x 1 * x 0 else if j = 2 ∧ i = 1 then γ * x 1 else 0

/-- The dissipation inequality, applied to the SIR model as a network with unit gains, bounds the
derivative of $S + I + R$ by $B - \mu(S + I + R)$. -/
theorem sir_dissipation_of_balancingKinetics {β γ μ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (x : ZMod 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (B : ℝ) :
    (B - μ * x 0 - β * x 1 * x 0) + (β * x 1 * x 0 - (γ + μ) * x 1) + (γ * x 1 - μ * x 2) ≤
      -(μ * x 0 + μ * x 1 + μ * x 2) + B := by
  have hrate : ∀ y : ZMod 3 → ℝ, (∀ i, 0 ≤ y i) → ∀ j i, 0 ≤ sirRate β γ j i y := by
    intro y hy j i
    unfold sirRate
    split_ifs
    · exact mul_nonneg (mul_nonneg hβ (hy 1)) (hy 0)
    · exact mul_nonneg hγ (hy 1)
    · exact le_rfl
  obtain ⟨-, h⟩ := balancingKinetics_dissipation (sirRate β γ) (sirRate β γ)
    (fun _ s => μ * s) (fun i w => if i = 0 then w else 0) (fun _ _ => 1)
    (fun _ => ⟨one_pos, one_pos⟩) (fun y hy i => ⟨hrate y hy _ _, hrate y hy _ _⟩)
    (fun y _ i => ⟨by simp, by simp⟩) 0 (fun _ => by norm_num) (by simp) (fun _ => 1)
    (fun i => by simp)
  have hs : ∀ f : ZMod 3 → ℝ, ∑ i, f i = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  have := h x (fun i => if i = 0 then B else 0) hx
  simp only [hs, sirRate, one_mul] at this
  have e1 : ((0 : ZMod 3) - 1) = 2 := by decide
  have e2 : ((1 : ZMod 3) - 1) = 0 := by decide
  have e3 : ((2 : ZMod 3) - 1) = 1 := by decide
  have e4 : ((0 : ZMod 3) + 1) = 1 := by decide
  have e5 : ((1 : ZMod 3) + 1) = 2 := by decide
  have e6 : ((2 : ZMod 3) + 1) = 0 := by decide
  simp only [e1, e2, e3, e4, e5, e6] at this
  convert this using 1
  · simp (config := { decide := true })
    ring
  · simp (config := { decide := true })

/-- The disease-free equilibrium solves the SIR model and its total population is constant. -/
theorem diseaseFree_totalPopulation {B μ β γ : ℝ} (hμ : μ ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => (fun _ : ℝ => B / μ) s + (fun _ : ℝ => (0 : ℝ)) s +
      (fun _ : ℝ => (0 : ℝ)) s) 0 t := by
  have h := sir_hasDerivAt_totalPopulation (S := fun _ => B / μ) (I := fun _ => 0)
    (R := fun _ => 0) (B := fun _ => B) (μ := μ) (β := β) (γ := γ) (t := t)
    (by convert hasDerivAt_const t (B / μ) using 1; field_simp; ring)
    (by convert hasDerivAt_const t (0 : ℝ) using 1; ring)
    (by convert hasDerivAt_const t (0 : ℝ) using 1; ring)
  convert h using 1
  field_simp
  ring

end DomainsTest.Biology.Epidemiology.BalancingKineticsSmallGain
