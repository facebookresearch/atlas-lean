/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BoundedBurnsideProblem

namespace BoundedBurnsideProblemTest

open MathlibExt.GroupTheory.BoundedBurnside
open MathlibExt.GroupTheory.BoundedBurnsideProblem
open MathlibExt.GroupTheory.BoundedBurnsideProblemWanted

example : ¬ (∀ (G : Type) [Group G] (_ : Group.FG G) (n : ℕ) (_ : n > 0)
    (_ : ∀ g : G, g ^ n = 1), Finite G) := bounded_burnside_problem_refuted

example : ∃ (n : ℕ) (U : Subgroup (FreeGroup (Fin 2))), 0 < n ∧ U.Normal ∧
    Infinite (FreeGroup (Fin 2) ⧸ U) ∧ ∀ g, g ^ n ∈ U := by
  obtain ⟨n, U, hn, hU, hi, hpow⟩ := exists_quotient
  exact ⟨n, U, hn, hU, Subgroup.index_eq_zero_iff_infinite.mp hi, hpow⟩

example : ∃ (n : ℕ) (L Δ τ ρ : ℝ), Scale n L Δ τ ρ ∧ Stage n L Δ τ wd := by
  obtain ⟨n, L, Δ, τ, ρ, hC, hτ⟩ := exists_scale
  exact ⟨n, L, Δ, τ, ρ, hC, stage_zero hC.toConst hτ⟩

example {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}
    (hS : Stage n L Δ τ d) (hC : SConst n L Δ τ ρ) (x : Γ) (k : Γ) (hk : k ∈ rel d n L) :
    dq d n L ρ x (k * x) = 0 := by
  have hρ : 0 ≤ ρ := le_trans (by norm_num) hC.rho_ge
  rw [dq_rel_right hS.lhyp hρ hk, dq_self hS.lhyp hρ]

end BoundedBurnsideProblemTest
