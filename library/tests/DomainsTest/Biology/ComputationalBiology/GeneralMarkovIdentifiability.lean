/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.GeneralMarkovIdentifiability
import Mathlib.Tactic.FinCases

/-!
# The general Markov model on a single edge

With just two taxa there is no branching vertex. Check the leaf law and recover the
forward kernel directly, allowing off-diagonal or diagonal entries to vanish.
-/

namespace DomainsTest.Biology.ComputationalBiology.GeneralMarkovIdentifiability

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
open WantedExt.Biology.ComputationalBiology.GeneralMarkovIdentifiabilityWanted
open Finset

private def edge : UnrootedPhyloTree (Fin 2) where
  V := Fin 2
  G := SimpleGraph.pathGraph 2
  isTree := SimpleGraph.isTree_pathGraph_add_one 1
  label := id
  label_injective := Function.injective_id
  degree_eq_one_iff v := by
    rw [iff_true_intro (show v ∈ Set.range (id : Fin 2 → Fin 2) from ⟨v, rfl⟩), iff_true]
    fin_cases v <;> decide
  three_le_degree v hv := (hv ⟨v, rfl⟩).elim

variable {K : Type} [Fintype K]

private theorem leaf_law (p : (Fin 2 → K) → ℝ) : terminalDist edge p = p := by
  have full {X : Type} (T : UnrootedPhyloTree X) (surj : Function.Surjective T.label)
      (q : (T.V → K) → ℝ) (u : T.V → K) : terminalDist T q (u ∘ T.label) = q u := by
    classical
    unfold terminalDist
    refine sum_eq_single_of_mem u (mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩) ?_
    intro v hv hne
    apply (hne _).elim
    funext x
    obtain ⟨y, rfl⟩ := surj x
    exact (mem_filter.mp hv).2 y
  exact funext (full edge Function.surjective_id p)

private theorem forward [DecidableEq K] (π : K → ℝ) (hπ : ∀ i, 0 < π i) (A : Matrix K K ℝ)
    (hA : ∀ i, ∑ j, A i j = 1) :
    transition (fun σ : Fin 2 → K => π (σ 0) * A (σ 0) (σ 1)) 0 1 = A := by
  let _ : DecidableEq (Fin 2) := fun a b => Classical.propDecidable (a = b)
  let p (σ : Fin 2 → K) := π (σ 0) * A (σ 0) (σ 1)
  have pair (i j : K) : (∑ σ ∈ univ.filter (fun σ : Fin 2 → K => σ 0 = i ∧ σ 1 = j), p σ) =
      π i * A i j := by
    rw [sum_eq_single_of_mem ![i, j] (mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩)]
    · rfl
    intro σ hσ hn
    obtain ⟨h₀, h₁⟩ := (mem_filter.mp hσ).2
    apply (hn _).elim
    funext x
    fin_cases x
    · exact h₀
    · exact h₁
  ext i j
  have hm : marginal p 0 i = π i := by
    rw [marginal, ← sum_fiberwise _ (fun σ : Fin 2 → K => σ 1)]
    simp only [filter_filter, pair, ← mul_sum, hA, mul_one]
  change transition p 0 1 i j = _
  rw [transition, pair, hm, mul_div_cancel_left₀ _ (hπ i).ne']

end DomainsTest.Biology.ComputationalBiology.GeneralMarkovIdentifiability
