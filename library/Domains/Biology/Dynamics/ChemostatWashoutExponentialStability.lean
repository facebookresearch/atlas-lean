/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ChemostatWashoutStability
import Domains.Biology.Dynamics.ChemostatInvariance
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Unconditional exponential stability of chemostat washout

For positive Monod parameters, dilution rate, feed substrate concentration and yield, and a
dilution rate above the critical rate `Dc = μ(Sf)`, every initial state in the closed quadrant
near the washout state `(0, Sf)` has a solution of the chemostat equations on `[0, ∞)`, and
every such solution converges to washout exponentially fast, in the maximum norm.

## Main results

* `washout_exponentially_stable`: existence on `[0, ∞)` and the exponential bound for initial
  states in the closed quadrant within `δ` of washout.

## Implementation notes

The statement is derived here, from two results on `main`: the conditional decay estimate
`washout_linearization_and_exponential_decay`, which assumes a solution with a two-sided
derivative at every time `t ≥ 0`, and the global existence of forward solutions from the
closed quadrant, `exists_forward_monod_solution`. An integral curve on `[0, ∞)` has only a
one-sided derivative at `0`; its shift by `τ > 0` has a two-sided derivative at every `t ≥ 0`,
so the estimate applies to the shift, and letting `τ → 0⁺` gives it for the curve itself.

## References

* James B. Rawlings and John G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd ed., paperback, seventh printing (November 2026), Nob Hill Publishing, freely distributed
  by the authors at https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/: §10.5, Eq. (10.18),
  p. 596 (the model), Eq. (10.19), the critical dilution rate and the washout steady state,
  p. 597, and Exercise 10.7, p. 615.
-/

public section

open Filter Set
open scoped Topology
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

namespace Domains.Biology.Dynamics.Chemostat

/-- A decay estimate for solutions with a two-sided derivative at every time `t ≥ 0` holds for
integral curves on `[0, ∞)`, which have only a one-sided derivative at `0`. -/
private theorem decay_of_isIntegralCurveOn_Ici {F : (Fin 2 → ℝ) → Fin 2 → ℝ} {w : Fin 2 → ℝ}
    {δ C α : ℝ}
    (hbound : ∀ x : ℝ → Fin 2 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) → ‖x 0 - w‖ < δ →
      ∀ t, 0 ≤ t → ‖x t - w‖ ≤ C * Real.exp (-(α * t)) * ‖x 0 - w‖)
    {x : ℝ → Fin 2 → ℝ} (hx : IsIntegralCurveOn x (fun _ ↦ F) (Ici 0)) (hx0 : ‖x 0 - w‖ < δ)
    {t : ℝ} (ht : 0 ≤ t) : ‖x t - w‖ ≤ C * Real.exp (-(α * t)) * ‖x 0 - w‖ := by
  have hshift : ∀ τ : ℝ, 0 < τ → ∀ s, 0 ≤ s →
      HasDerivAt (fun s ↦ x (s + τ)) (F (x (s + τ))) s := by
    intro τ hτ s hs
    have hpos : 0 < s + τ := by linarith
    exact ((hx (s + τ) hpos.le).hasDerivAt (Ici_mem_nhds hpos)).comp_add_const s τ
  have hlim : ∀ s, 0 ≤ s → Tendsto (fun τ ↦ x (s + τ)) (𝓝[>] 0) (𝓝 (x s)) := by
    intro s hs
    have hadd : Tendsto (fun τ : ℝ ↦ s + τ) (𝓝[>] 0) (𝓝[Ici 0] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (continuous_const_add s).tendsto (0 : ℝ)
        rw [add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact mem_Ici.2 (by linarith [mem_Ioi.1 hτ])
    exact ((hx s hs).continuousWithinAt).tendsto.comp hadd
  have h0 : Tendsto (fun τ ↦ ‖x τ - w‖) (𝓝[>] 0) (𝓝 ‖x 0 - w‖) := by
    have h := hlim 0 le_rfl
    simp only [zero_add] at h
    exact (h.sub_const w).norm
  refine le_of_tendsto_of_tendsto ((hlim t ht).sub_const w).norm
    (h0.const_mul (C * Real.exp (-(α * t)))) ?_
  filter_upwards [h0 (Iio_mem_nhds hx0), self_mem_nhdsWithin] with τ hτδ hτ
  have h := hbound (fun s ↦ x (s + τ)) (hshift τ hτ) (by simpa using hτδ) t ht
  simpa using h

/-- **Unconditional exponential stability of chemostat washout.** Let `μm, Ks, D, Sf, y > 0`,
let `μ(S) = μm S / (Ks + S)` be the Monod rate (with real division, as in the chemostat
field), and suppose that `D > Dc`, where `Dc = μ(Sf)` is the critical dilution rate. Consider
the chemostat balances `X' = (μ(S) - D) X` and `S' = D (Sf - S) - μ(S) X / y`, on states
`(X, S)` indexed by `Fin 2` (biomass at `0`, substrate at `1`), and the washout state
`w = (0, Sf)`. Then there are `δ, C, α > 0` such that, for every initial state `x₀` in the
closed quadrant `X ≥ 0`, `S ≥ 0` with `‖x₀ - w‖ < δ` in the maximum norm
`‖(X, S)‖ = max (|X|, |S|)`:

* there is a solution `x` of the balances on `[0, ∞)` with `x(0) = x₀`, with the derivative at
  `0` taken within `[0, ∞)`;
* every such solution satisfies `‖x(t) - w‖ ≤ C e^{-α t} ‖x₀ - w‖` for every `t ≥ 0`.

Source: derived here. J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design
Fundamentals*, 2nd ed., seventh printing (November 2026), the authors' free posting, state the
model (§10.5, Eq. (10.18), p. 596), the washout steady state `Xs = 0`, `Ss = Sf` and the
critical dilution rate `Dc = μm Sf / (Ks + Sf)` (Eq. (10.19) and the text after it, p. 597),
and say that the washout steady state is stable for `D > Dc`, which their Exercise 10.7
(p. 615) asks the reader to show. The exponential bound, the existence on `[0, ∞)` and the
bound for every solution on `[0, ∞)` are derived here. -/
theorem washout_exponentially_stable {μm Ks D Sf y : ℝ} (hμm : 0 < μm) (hKs : 0 < Ks)
    (hD : 0 < D) (hSf : 0 < Sf) (hy : 0 < y) (hDc : mmRate μm Ks Sf < D) :
    ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x₀ : Fin 2 → ℝ, 0 ≤ x₀ → ‖x₀ - ![0, Sf]‖ < δ →
      (∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
        IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate μm Ks) D Sf y) (Ici 0)) ∧
      ∀ x : ℝ → Fin 2 → ℝ, x 0 = x₀ →
        IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate μm Ks) D Sf y) (Ici 0) →
          ∀ t, 0 ≤ t → ‖x t - ![0, Sf]‖ ≤ C * Real.exp (-(α * t)) * ‖x₀ - ![0, Sf]‖ := by
  obtain ⟨-, -, hdecay, -⟩ := washout_linearization_and_exponential_decay hμm hKs hD hSf hy
  obtain ⟨-, -, -, -, δ, C, α, hδ, hC, hα, hbound⟩ := hdecay hDc
  refine ⟨δ, C, α, hδ, hC, hα, fun x₀ h₀ hx₀ ↦ ⟨?_, fun x hx0 hx t ht ↦ ?_⟩⟩
  · obtain ⟨x, hx0, hx, -⟩ := (exists_forward_monod_solution hD hy hμm hKs hSf.le h₀).1
    exact ⟨x, hx0, hx⟩
  · subst hx0
    exact decay_of_isIntegralCurveOn_Ici hbound hx hx₀ ht

end Domains.Biology.Dynamics.Chemostat
