/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ErlangSIRIsolation

/-!
# Bang-bang optimal isolation in the Erlang SIR model, with at most two switches

The SIR model with an `n`-stage Erlang infectious period in cumulative coordinates (`State`,
`field`), its admissible isolation controls with their trajectories and first extinction times
(`IsAdmissible`) and the cost `∫₀ᵀ (A u + β S Yₙ) dt` (`cost`) are those of
`Domains.Biology.Epidemiology.ErlangSIRIsolation`, which also proves that an optimal control
exists (`exists_optimal_isolation`). This file states the shape of every optimal control.

## Main results

* `bang_bang_optimal_isolation` (wanted): every optimal isolation control takes only the values
  `0` and `u_max` almost everywhere on `[0, T]`, and, unless it vanishes almost everywhere, it is
  almost everywhere `0`, then `u_max` on an interval `[τ₁, τ₂] ⊆ [0, T]`, then `0`.

## References

* L. Bolzoni, R. Della Marca and M. Groppi, *On the optimal control of SIR model with
  Erlang-distributed infectious period: isolation strategies*, Journal of Mathematical Biology
  83 (2021), article 36, Section 2, equations (2), (4)–(5) and (7), and Theorem 2
  (equation (13)), doi:10.1007/s00285-021-01668-1.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ErlangSIRBangBangIsolationWanted

open MeasureTheory Set
open WantedExt.Biology.ErlangSIRIsolationWanted

/-- **Optimal isolation in the Erlang SIR model is bang-bang with at most two switches.**
Take `n ≥ 1` infectious stages, transmission rate `β > 0`, `γ > 0` (stage rate `μ = n γ`),
maximal isolation rate `u_max > 0`, relative isolation cost `A ≥ 0` and extinction threshold
`0 < ε < 1`, with initial state `x₀ = (S(0), Y₁(0), …, Yₙ(0))` satisfying `S(0) > 0`,
`0 ≤ Y₁(0) ≤ ⋯ ≤ Yₙ(0)` and `Yₙ(0) > ε`. Let `(u, x, T)` be optimal: admissible
(`IsAdmissible`: `x` is the trajectory of `u` and `T` its first extinction time, the first
time with `Yₙ = ε`), with cost at most that of every admissible `(v, y, τ)`, each competitor
with its own trajectory and extinction time. Then:

* `u` is bang-bang: `u t = 0` or `u t = u_max` for almost every `t ∈ [0, T]`;
* if `u` does not vanish almost everywhere on `[0, T]`, there are `0 ≤ τ₁ ≤ τ₂ ≤ T` such that,
  for almost every `t ∈ [0, T]`, `u t = u_max` when `t ∈ [τ₁, τ₂]` and `u t = 0` otherwise.

Admissibility and cost do not change when `u` is changed on a null set, so the source's
pointwise profile is stated almost everywhere on `[0, T]`; the endpoints `τ₁`, `τ₂` carry no
measure.

Source: L. Bolzoni, R. Della Marca and M. Groppi, "On the optimal control of SIR model with
Erlang-distributed infectious period: isolation strategies", Journal of Mathematical Biology
83 (2021), article 36, Section 2, equations (2), (4)–(5) and (7), and Theorem 2
(equation (13)), https://doi.org/10.1007/s00285-021-01668-1. -/
theorem_wanted bang_bang_optimal_isolation (n : ℕ) (β γ u_max A ε : ℝ) (x₀ : State n)
    (hn : 1 ≤ n) (hβ : 0 < β) (hγ : 0 < γ) (hu_max : 0 < u_max) (hA : 0 ≤ A)
    (hε_pos : 0 < ε) (hε_lt_one : ε < 1) (hS₀ : 0 < x₀ 0)
    (hY₀_nonneg : ∀ i : Fin n, 0 ≤ x₀ i.succ)
    (hY₀_ordered : Monotone (fun i : Fin n => x₀ i.succ))
    (hYₙ : ε < x₀ (Fin.last n))
    (u : ℝ → ℝ) (x : ℝ → State n) (T : ℝ)
    (hadm : IsAdmissible n β γ u_max A ε x₀ u x T)
    (hopt : ∀ (v : ℝ → ℝ) (y : ℝ → State n) (τ : ℝ),
      IsAdmissible n β γ u_max A ε x₀ v y τ → cost n β A u x T ≤ cost n β A v y τ) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), u t = 0 ∨ u t = u_max) ∧
      (¬ u =ᵐ[volume.restrict (Icc 0 T)] 0 →
        ∃ τ₁ τ₂ : ℝ, 0 ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧ τ₂ ≤ T ∧
          ∀ᵐ t ∂volume.restrict (Icc 0 T), u t = if t ∈ Icc τ₁ τ₂ then u_max else 0)

end WantedExt.Biology.Epidemiology.ErlangSIRBangBangIsolationWanted
