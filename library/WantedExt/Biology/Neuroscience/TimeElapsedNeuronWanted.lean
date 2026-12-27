/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.McKendrickVonFoerster
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

namespace WantedExt.Biology.Neuroscience.TimeElapsedNeuronWanted

open Domains.Biology.Epidemiology.McKendrickVonFoerster
open Filter MeasureTheory Set
open scoped Topology

/-- **One jump per period in the time-elapsed neuron model.** For any real `α > 0`, set
`L = 1 / (2 exp α - 1)` and `H = exp α / (2 exp α - 1)`. Then `0 < L < H < 1`. The refractory
threshold `σ` is `2α` on `[0,L]`, `2α - log x + log L` between `L` and `H`, and `α` on `[H,∞)`.
On the nonnegative half-line it takes values in `[α,2α]` and is Lipschitz with constant
`K = 2 exp α - 1 > 1`, the supremum of `|σ'|` on `(L,H)`.

Let `N(t) = H exp(-r)` where `r` is the representative of `t` modulo `α` in `[0,α)`. This
activity is `α`-periodic, equals `H exp(-t)` on `[0,α)` and has left limit `L` at zero.
For real time `t` and age `s ≥ 0` since the last discharge, let `p(t,s)` be one for
`s ≥ σ(N(t))` and zero otherwise. Define the density along characteristics by
`n(t,s) = N(t-s) exp(-∫_{t-s}^t p(u,s-t+u) du)`, with integrable integrand on that interval.

Then `n` is `α`-periodic in time and solves `∂ₜ n + ∂ₛ n = -p n` along characteristics on
every finite time interval, with its own initial profile and inflow `N`. At each real `t`,
`0 ≤ n(t,s) ≤ 1` for all `s ≥ 0`, the age profile is integrable with total mass one, and
`n(t,0) = N(t) = ∫_{σ(N(t))}^∞ n(t,s) ds`.

The source prescribes `N` on the open period; here the jump takes its right-hand value.
We use the inclusive switch as in (10); (8) uses a strict switch. The source does not prove
Theorem 3 separately for the inclusive convention. No pointwise identification of the two
densities on characteristics that follow the threshold is intended.

Source: [K. Pakdaman, B. Perthame and D. Salort, *Relaxation and self-sustained oscillations
in the time elapsed neuron network model* (arXiv:1109.3014v2, §§2–3, (1)–(3), (8), (10);
§§5–5.1, (28)–(31), Theorem 3 and its proof, pp. 13–15)][pakdaman2011relaxation]. -/
public theorem_wanted oneJumpPeriodicSolution {α : ℝ} (hα : 0 < α) :
    let K := 2 * Real.exp α - 1
    let L := 1 / K
    let H := Real.exp α / K
    let σ (x : ℝ) :=
      if x ≤ L then 2 * α else if x < H then 2 * α - Real.log x + Real.log L else α
    let N (t : ℝ) := H * Real.exp (-toIcoMod hα 0 t)
    let p (t s : ℝ) : ℝ := if σ (N t) ≤ s then 1 else 0
    let n (t s : ℝ) := N (t - s) * Real.exp (-charIntegral p t s s)
    0 < L ∧ L < H ∧ H < 1 ∧
    MapsTo σ (Ici 0) (Icc α (2 * α)) ∧ LipschitzOnWith K.toNNReal σ (Ici 0) ∧
    IsLUB ((fun x => |deriv σ x|) '' Ioo L H) K ∧ 1 < K ∧
    Function.Periodic N α ∧ (∀ t ∈ Ico 0 α, N t = H * Real.exp (-t)) ∧
    Tendsto N (𝓝[<] 0) (𝓝 L) ∧
    (∀ s ≥ 0, Function.Periodic (fun t => n t s) α) ∧
    (∀ u : ℝ, ∀ T ≥ 0, IsSolution T (fun t s => -(p (u + t) s * n (u + t) s))
      (n u) (fun t => N (u + t)) (fun t => n (u + t))) ∧
    ∀ t : ℝ, (∀ s ≥ 0, IntervalIntegrable (fun u => p u (s - t + u)) volume (t - s) t ∧
      n t s ∈ Icc 0 1) ∧ IntegrableOn (n t) (Ici 0) ∧
      (∫ s in Ici 0, n t s) = 1 ∧ n t 0 = N t ∧ (∫ s in Ici (σ (N t)), n t s) = N t

end WantedExt.Biology.Neuroscience.TimeElapsedNeuronWanted
