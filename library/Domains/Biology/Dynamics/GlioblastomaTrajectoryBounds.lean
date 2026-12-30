/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.GlioblastomaTrajectoryBounds.Decay
public import Domains.Biology.Dynamics.GlioblastomaTrajectoryBounds.Jacobian

/-!
# Convergence to the tumor-free equilibrium under trajectory bounds

The upper bounds in the threshold may depend on the initial state. A single triple of
bounds also gives a criterion on any family of positive initial states.
-/

public section

namespace Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound

open Domains.Biology.Ecology.ConsumerResourceInvasion (IsLocallyAsymptoticallyStableOn)
open Filter Set Topology

/-- **Convergence under trajectory bounds.** For positive parameters, there exists a positive
root `s` of the tumor-free balance equation such that `(0,s,0)` is stationary. Every forward
solution with strictly positive initial counts stays strictly positive and admits positive
coordinate upper bounds for all `t ≥ 0`, with `bC = max(C(0), Cmax)`. These bounds may depend
on the solution.

For any positive upper bounds `b` valid along such a solution for all `t ≥ 0`, the liminf
of the T-cell count is at least `β(b) = aT / ((1 + ρ bT (bT + εC bC)) (r bM + dT))`.
If `λ < η β(b)`, the solution converges to `(0,s,0)` and the tumor count tends to zero
with `C(t) ≤ A exp(-c t)` for every `t ≥ 0` for some `A, c > 0` specific to that solution.
Then `β(b) ≤ s`, `λ < η s`, and the equilibrium is locally asymptotically stable in the
ambient space. If the same bounds hold for every solution from a strictly positive initial
state in a set and satisfy `λ < η β(b)`, all those solutions converge to `(0,s,0)`.

Source: [H. G. Anderson et al., *Global stability and parameter analysis reinforce therapeutic
targets of PD-L1-PD-1 and MDSCs for glioblastoma* (§3, Theorem 5)
(not read; unverified)][anderson2024glioblastoma]. -/
theorem convergence (P : Parameters) :
    ∃ s, Root P s ∧ P.rhs (equilibrium s) = 0 ∧
      (∀ u, Solution P u → Positive (u 0) →
        (∀ t, 0 ≤ t → Positive (u t)) ∧
        ∃ b, Positive b ∧ BoundedBy u b ∧ b 0 = max (u 0 0) P.cMax) ∧
      ∀ b, Positive b →
        (∀ u, Solution P u → Positive (u 0) → BoundedBy u b →
          P.beta b ≤ liminf (fun t => u t 1) atTop ∧
          (P.lam < P.η * P.beta b →
            Tendsto u atTop (𝓝 (equilibrium s)) ∧ Tendsto (fun t => u t 0) atTop (𝓝 0) ∧
            (∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ t, 0 ≤ t → u t 0 ≤ A * Real.exp (-c * t)) ∧
            P.beta b ≤ s ∧ P.lam < P.η * s ∧
            IsLocallyAsymptoticallyStableOn P.rhs univ (equilibrium s))) ∧
        (∀ S : Set State, (∀ u, Solution P u → Positive (u 0) → u 0 ∈ S → BoundedBy u b) →
          P.lam < P.η * P.beta b →
          ∀ u, Solution P u → Positive (u 0) → u 0 ∈ S → Tendsto u atTop (𝓝 (equilibrium s))) := by
  obtain ⟨⟨s, hs⟩, he⟩ := root_and_stationary P
  refine ⟨s, hs, he s hs, fun _ hu h0 => ⟨hu.positive h0, hu.bounded h0⟩, ?_⟩
  intro b _
  constructor
  · intro u hu h0 hb
    have hinf := hu.beta_le_liminf h0 hb
    refine ⟨hinf, fun h => ?_⟩
    obtain ⟨hC, hdec⟩ := hu.tumor_decay h0 hb h
    have hlim := hu.tendsto_of_tumor h0 hb hs hC
    have hT : Tendsto (fun t => u t 1) atTop (𝓝 s) := tendsto_pi_nhds.mp hlim 1
    have hβ := hinf.trans_eq hT.liminf_eq
    have hstrict := h.trans_le (mul_le_mul_of_nonneg_left hβ P.η_pos.le)
    exact ⟨hlim, hC, hdec, hβ, hstrict, local_stability hs hstrict⟩
  · intro S hb h u hu h0 hS
    have hbound := hb u hu h0 hS
    exact hu.tendsto_of_tumor h0 hbound hs (hu.tumor_decay h0 hbound h).1

end Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound
