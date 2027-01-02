/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.QBellmanResidualBounds

/-!
# Tests for the one-sided bounds from one Q-form Bellman step

* A constant residual `T Q - Q = c` determines `Q*` exactly: `Q* = T Q + γ c / (1 - γ)`.
* The span stopping rule: with `m` and `M` the least and largest values of `T Q - Q`, a policy
  greedy for `Q` exists, and its value is within `(M - m) / (1 - γ)` of `V*`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.QBellmanResidualBounds

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

-- A constant residual determines the optimal action values.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Q : S × A → ℝ} {c : ℝ}
    (hc : ∀ p, qBellman M γ Q p - Q p = c) (p : S × A) :
    optimalQ M γ hM hγ0 hγ1 p = qBellman M γ Q p + γ * c / (1 - γ) := by
  have h := ((qBellman_residual_bounds hM hγ0 hγ1 (fun p => (hc p).ge)
    fun p => (hc p).le).1 p)
  exact le_antisymm h.2 h.1

-- The span stopping rule, with a greedy policy chosen for `Q`.
example [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (Q : S × A → ℝ) :
    ∃ π : S → A, ∀ s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun p => qBellman M γ Q p - Q p) -
        Finset.univ.inf' Finset.univ_nonempty (fun p => qBellman M γ Q p - Q p)) / (1 - γ) := by
  choose π hπ using fun s : S =>
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun b : A => Q (s, b)
  refine ⟨π, ?_⟩
  have hlo : ∀ p, Finset.univ.inf' Finset.univ_nonempty (fun p => qBellman M γ Q p - Q p) ≤
      qBellman M γ Q p - Q p := fun p =>
    Finset.inf'_le (fun p => qBellman M γ Q p - Q p) (Finset.mem_univ p)
  have hhi : ∀ p, qBellman M γ Q p - Q p ≤
      Finset.univ.sup' Finset.univ_nonempty (fun p => qBellman M γ Q p - Q p) := fun p =>
    Finset.le_sup' (fun p => qBellman M γ Q p - Q p) (Finset.mem_univ p)
  exact ((qBellman_residual_bounds hM hγ0 hγ1 hlo hhi).2 π fun s => (hπ s).2.symm).2

end CSLibExtTest.Algorithms.Lean.MDP.QBellmanResidualBounds
