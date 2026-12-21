/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.BurnsTannock
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Well-posedness and steady states of the Burns–Tannock equation

`isSolution_const_iff` and `isSolution_zero` in `Domains.Biology.Dynamics.BurnsTannock`
give the steady-state equation and its trivial solution.
-/

@[expose] public section

open Domains.Biology.Dynamics.BurnsTannock Filter Set
open scoped NNReal Topology

namespace WantedExt.Biology.Dynamics.BurnsTannockWanted

/-- **Well-posedness and steady states of the Burns–Tannock stem cell equation.**
Take positive `f, θ, s, κ, γ, τ`, set `A = 2 exp(-γ τ)` and `β(q) = f θ^s / (θ^s + q^s)`.
For the equation `Q'(t) = -(κ + β(Q(t))) Q(t) + A β(Q(t - τ)) Q(t - τ)`:

* Every continuous nonnegative history on `[-τ, 0]` has a unique solution on `[-τ, ∞)`
  (right derivative for `t ≥ 0`). It stays between zero and a finite history-dependent bound
  for `t ≥ 0`. Its segments `u ↦ Q(t + u)` define a continuous semiflow on the history space.
  If `κ > f (A - 1)`, zero is Lyapunov stable and attracts every history in the uniform metric.
* A positive constant solution exists exactly for `κ < f (A - 1)`, equivalently
  `γ τ < log(2 f / (κ + f))`. In this region its only possible value is
  `Q* = θ (f (A - 1) / κ - 1)^(1/s)`. Increasing any of `κ, γ, τ` while not decreasing the
  others strictly lowers `Q*` within the region. With `f, θ, s` fixed, `Q*` tends to zero
  at each positive boundary triple where `κ = f (A - 1)`.
* For nonnegative concentrations, changing time to `t / τ` and concentration to `Q / θ`
  gives the equivalent unit-delay, unit-half-effect equation with four parameters
  `F = τ f`, `K = κ / f`, `s`, `A`: its entry maximum is `F` and differentiation rate `F K`.

Source: [D. C. De Souza and A. R. Humphries, *Dynamics of a mathematical hematopoietic
stem-cell population model* (§2, Theorem 2.1 and the steady-state analysis before
§2.1) (not read; unverified)][desouza2017hematopoietic]. -/
theorem_wanted wellPosedness_and_steadyStates {f θ s κ γ τ : ℝ}
    (hf : 0 < f) (hθ : 0 < θ) (hs : 0 < s) (hκ : 0 < κ) (hγ : 0 < γ) (hτ : 0 < τ) :
    let A := amplification γ τ
    let steady := fun q : ℝ => IsSolution f θ s κ A τ (fun _ => q) (fun _ => q)
    (∃ Φ : Flow ℝ≥0 C(Icc (-τ) 0, ℝ≥0),
      (∀ φ : C(Icc (-τ) 0, ℝ≥0),
        let ψ : ℝ → ℝ := fun t => if h : t ∈ Icc (-τ) 0 then (φ ⟨t, h⟩ : ℝ) else 0
        ∃ Q : ℝ → ℝ, IsSolution f θ s κ A τ ψ Q ∧
          (∀ R, IsSolution f θ s κ A τ ψ R → EqOn R Q (Ici (-τ))) ∧
          (∃ M : ℝ, ∀ t ≥ 0, Q t ∈ Icc 0 M) ∧
          ∀ (t : ℝ≥0) (u : Icc (-τ) 0), (Φ t φ u : ℝ) = Q (t + (u : ℝ))) ∧
      (f * (A - 1) < κ →
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ φ, dist φ 0 < δ → ∀ t, dist (Φ t φ) 0 < ε) ∧
        ∀ φ, Tendsto (fun t => Φ t φ) atTop (𝓝 0))) ∧
    ((∃ q, 0 < q ∧ steady q) ↔ κ < f * (A - 1)) ∧
    (κ < f * (A - 1) ↔ γ * τ < Real.log (2 * f / (κ + f))) ∧
    (κ < f * (A - 1) → ∀ q, 0 < q ∧ steady q ↔ q = steadyLevel f θ s κ γ τ) ∧
    (∀ κ' γ' τ' : ℝ, κ ≤ κ' → γ ≤ γ' → τ ≤ τ' → (κ < κ' ∨ γ < γ' ∨ τ < τ') →
      κ' < f * (amplification γ' τ' - 1) →
      steadyLevel f θ s κ' γ' τ' < steadyLevel f θ s κ γ τ) ∧
    (κ = f * (A - 1) →
      Tendsto (fun p : ℝ × ℝ × ℝ => steadyLevel f θ s p.1 p.2.1 p.2.2)
        (𝓝[{p : ℝ × ℝ × ℝ | p.1 < f * (amplification p.2.1 p.2.2 - 1)}] (κ, γ, τ)) (𝓝 0)) ∧
    (let F := τ * f
     let K := κ / f
     let scale := fun (x : ℝ → ℝ) (t : ℝ) => x (τ * t) / θ
     ∀ φ Q : ℝ → ℝ, (∀ t ≥ -τ, 0 ≤ Q t) →
       (IsSolution f θ s κ A τ φ Q ↔ IsSolution F 1 s (F * K) A 1 (scale φ) (scale Q)))

end WantedExt.Biology.Dynamics.BurnsTannockWanted
