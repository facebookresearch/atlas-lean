/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.FluidDynamics.LaminarFlowPorts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Free surface of a forced vortex

In rigid rotation, the height of a constant-pressure free surface is quadratic in the radius.

## i. Overview

In an open liquid region of constant density `ρ > 0`, take solid-body rotation with constant
angular velocity `Ω ≠ 0` about the upward vertical axis. The differentiable pressure satisfies
steady inviscid momentum balance with gravity `g > 0` as the only body force. On a connected
surface, each point lies on the boundary of a liquid component from which the pressure tends
to the same `p₀`. The liquid region itself need not be connected.

## ii. Key results

- `FluidDynamics.forced_vortex_free_surface`: one upward-opening paraboloid contains the surface.

## iii. Table of contents

- A. Pressure balance and surface height

## iv. References

- [H. Lamb, *Hydrodynamics* (6th ed., Dover printing, Ch. II, Art. 26, (1)–(2) and the
  free-surface conclusion, p. 28)][lamb1945hydrodynamics] (not read; unverified).
-/

open FlowCoordinateBernoulli Space Filter Topology

namespace FluidDynamics

/-! ## A. Pressure balance and surface height -/

/-- Let a homogeneous incompressible liquid of density `ρ > 0` rotate with velocity
`u = (-Ω y, Ω x, 0)` for constant `Ω ≠ 0`, with `z` upwards. In the open liquid region `D`, let
`p` be differentiable and satisfy the steady Euler equation `div (ρ u ⊗ u) = -∇p + ρ (0,0,-g)`
with gravity `g > 0` alone. Let `S` be a connected free surface: at each of its points the
pressure tends to the same `p₀` from a liquid component having that point on its boundary.
Then `Ω²/(2g)` is positive and there is one constant `C` on `S` such that the height is
`C + Ω² r²/(2g)`, where `r² = x² + y²`. The profile is derived here from the momentum balance.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Dover printing, Ch. II, Art. 26, (1)–(2) and the
free-surface conclusion, p. 28)][lamb1945hydrodynamics] (not read; unverified). -/
public theorem forced_vortex_free_surface {ρ Ω g : ℝ} (hρ : 0 < ρ) (hΩ : Ω ≠ 0) (hg : 0 < g)
    {D S : Set Space} (hD : IsOpen D) {p : Space → ℝ} (hp : DifferentiableOn ℝ p D)
    (hEuler : ∀ x ∈ D,
      matrixDiv 3 (fun y => ρ • Matrix.vecMulVec (rotVelocity Ω y) (rotVelocity Ω y)) x =
        -∇ p x + ρ • WithLp.toLp 2 ![0, 0, -g])
    (hS : IsConnected S) {p₀ : ℝ} (hfree : ∀ x ∈ S, ∃ y ∈ D,
      x ∈ frontier (connectedComponentIn D y) ∧ Tendsto p (𝓝[connectedComponentIn D y] x) (𝓝 p₀)) :
    0 < Ω ^ 2 / (2 * g) ∧
      ∃ C : ℝ, ∀ x ∈ S, x 2 = C + Ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2) / (2 * g) := by
  -- Compare with the known rotating Euler flow; the momentum fluxes are identical.
  have hd : D.EqOn (fderiv ℝ p) (fderiv ℝ (rotPressure ρ Ω g)) := by
    intro x hx
    have h := rotFlow_euler ρ Ω g
    have he := h.2.1 ⟨0⟩ x
    rw [CauchyFlow.matrixDiv_stress_eq_neg_grad_pressure_of_is_inviscid 3 _ _ h.2.2,
      Pi.neg_apply] at he
    simp only [FluidFlow.momentumDensity, rotFlow, Time.deriv_const, zero_add] at he
    have hgrad : ∇ p x = ∇ (rotPressure ρ Ω g) x :=
      neg_injective (add_right_cancel ((hEuler x hx).symm.trans he))
    ext v
    rw [← grad_inner_repr_eq, hgrad, grad_inner_repr_eq]
  have hq : Differentiable ℝ (rotPressure ρ Ω g) := by unfold rotPressure; fun_prop
  -- Each open component meets a fixed countable dense set. Its pressure offset can be
  -- read at any such meeting point, so only countably many surface levels are possible.
  obtain ⟨T, hT, hdense⟩ := TopologicalSpace.exists_countable_dense Space
  have hc : (rotPressure ρ Ω g '' S).Countable := by
    refine (hT.image (fun z => p₀ - (p z - rotPressure ρ Ω g z))).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy, hlim⟩ := hfree x hx
    have ho : IsOpen (connectedComponentIn D y) := hD.connectedComponentIn
    have hs := connectedComponentIn_subset D y
    obtain ⟨a, ha⟩ := ho.exists_eq_add_of_fderiv_eq isPreconnected_connectedComponentIn
      (hp.mono hs) hq.differentiableOn (hd.mono hs)
    obtain ⟨z, hz, hz'⟩ := hdense.exists_mem_open ho ⟨y, mem_connectedComponentIn hy⟩
    have : (𝓝[connectedComponentIn D y] x).NeBot := mem_closure_iff_clusterPt.mp hxy.1
    have heq : p₀ = rotPressure ρ Ω g x + a :=
      tendsto_nhds_unique_of_eventuallyEq hlim (hq.continuous.continuousWithinAt.add_const a)
        (ha.eventuallyEq_of_mem self_mem_nhdsWithin)
    exact ⟨z, hz, by simp only [ha hz', heq, add_sub_cancel_left, add_sub_cancel_right]⟩
  -- A connected subset of these levels is a singleton.
  have hlevel : (rotPressure ρ Ω g '' S).Subsingleton :=
    hc.isTotallyDisconnected _ (Set.Subset.refl _) (hS.isPreconnected.image _
      hq.continuous.continuousOn)
  obtain ⟨b, hb⟩ := hS.nonempty
  refine ⟨div_pos (sq_pos_of_ne_zero hΩ) (mul_pos two_pos hg), -rotPressure ρ Ω g b / (ρ * g), ?_⟩
  intro x hx
  rw [← hlevel (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hb)]
  unfold rotPressure
  field_simp
  ring

end FluidDynamics
