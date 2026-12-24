/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StochasticCRNRegeneration
import Domains.Biology.Dynamics.StochasticReactionBalance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for reaction and Markov chain detailed balance -/

namespace DomainsTest.Biology.Dynamics.StochasticReactionBalance

open Domains.Biology.Dynamics.StochasticReactionBalance
open MathlibExt.Biology.Dynamics.ComplexBalanced (ReactionNetwork)
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration (massAction)
open MathlibExt.Biology.Dynamics.SystemsBiology (propensity)
open WantedExt.Biology.AttractorsReachabilityWanted (forwardReachable backwardReachable)

-- The two reaction pairs in 2A ⇌ A + B ⇌ 2B have the same displacement up to sign.
private def network : ReactionNetwork (Fin 2) (Fin 4) where
  src := ![![2, 0], ![1, 1], ![1, 1], ![0, 2]]
  prod := ![![1, 1], ![2, 0], ![0, 2], ![1, 1]]

private def rev : Fin 4 → Fin 4 := ![1, 0, 3, 2]

example : HasReactionDetailedBalance network (fun _ => 1) rev := by
  apply HasReactionDetailedBalance.of_rate_eq (c := fun _ => 1)
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · exact fun _ => one_pos
  · intro i; simp [ReactionNetwork.rate]

private noncomputable def rates : Fin 4 → ℝ := ![1, 1, 2, 1]

private theorem rates_pos : ∀ i, 0 < rates i := by
  intro i; fin_cases i <;> norm_num [rates]

example : ¬ HasReactionDetailedBalance network rates rev := by
  rintro ⟨c, hc, _, h⟩
  have h₀ : c 0 ^ 2 = c 0 * c 1 := by
    simpa [ReactionNetwork.rate, network, rates, rev, Fin.prod_univ_succ] using h 0
  have h₂ : 2 * (c 0 * c 1) = c 1 ^ 2 := by
    simpa [ReactionNetwork.rate, network, rates, rev, Fin.prod_univ_succ] using h 2
  have heq : c 0 = c 1 := mul_left_cancel₀ (hc 0).ne' (by rw [← sq]; exact h₀)
  rw [heq] at h₂
  nlinarith [mul_pos (hc 1) (hc 1)]

-- Both forward reactions contribute at (2, 1), neither at (1, 0).
example :
    let M := massAction network rates (fun i => (rates_pos i).le)
    M.generator (Pi.single ![1, 2] 1) ![2, 1] = 6 ∧
    M.generator (Pi.single ![0, 1] 1) ![1, 0] = 0 := by
  norm_num [massAction, StochasticCRN.generator, StochasticCRN.jump, propensity,
    ReactionNetwork.propensity, network, rates, Pi.single_apply, funext_iff, Fin.forall_fin_succ,
    Fin.sum_univ_succ, Fin.prod_univ_succ, Nat.descFactorial]

-- All states are absorbing when there are no reactions.
example (N : ReactionNetwork (Fin 2) (Fin 0)) (k : Fin 0 → ℝ) (hk : ∀ i, 0 ≤ k i) :
    HasChainDetailedBalance (massAction N k hk) := by
  apply HasChainDetailedBalance.of_isDetailedBalance (π := fun _ => 1) (fun _ => one_pos)
  intro i j
  simp [StochasticCRN.generator]

-- In 0 → A → 2A → 0, the states 0 and 1 communicate, but 1 cannot jump directly to 0.
private def cycle : ReactionNetwork (Fin 1) (Fin 3) where
  src := ![![0], ![1], ![2]]
  prod := ![![1], ![2], ![0]]

example : ¬ HasChainDetailedBalance (massAction cycle (fun _ => 1) (fun _ => zero_le_one)) := by
  let M := massAction cycle (fun _ => 1) (fun _ => zero_le_one)
  let Q := fun x y : Fin 1 → ℕ => M.generator (Pi.single y 1) x
  have rates : 0 < Q ![0] ![1] ∧ 0 < Q ![1] ![2] ∧ 0 < Q ![2] ![0] ∧ Q ![1] ![0] = 0 := by
    norm_num [Q, M, massAction, StochasticCRN.generator, StochasticCRN.jump, propensity,
      ReactionNetwork.propensity, cycle, Pi.single_apply, funext_iff, Fin.forall_fin_succ,
      Fin.sum_univ_succ, Fin.prod_univ_succ, Nat.descFactorial]
  obtain ⟨h₀₁, h₁₂, h₂₀, h₁₀⟩ := rates
  let step := fun x y => 0 < Q x y
  let C := forwardReachable step ![0] ∩ backwardReachable step ![0]
  let a : C := ⟨![0], Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  let b : C := ⟨![1], Relation.ReflTransGen.single h₀₁,
    Relation.ReflTransGen.tail (b := ![2]) (Relation.ReflTransGen.single h₁₂) h₂₀⟩
  intro h
  obtain ⟨π, hπ, hdb⟩ := h ![0]
  have he := hdb a b
  change π a * Q ![0] ![1] = π b * Q ![1] ![0] at he
  rw [h₁₀, mul_zero] at he
  exact (mul_pos (hπ a) h₀₁).ne' he

end DomainsTest.Biology.Dynamics.StochasticReactionBalance
