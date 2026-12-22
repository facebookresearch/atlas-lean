/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MoranPhaseTransitionFixationProbPhaseTransition
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.NormNum

/-!
# Tests for the Moran fixation phase transition

The quantitative bounds are instantiated on stars, and the trichotomy is tested
on complete graphs. Both families have arbitrarily large finite size.
-/

namespace DomainsTest.Biology.Ecology.MoranPhaseTransitionFixationProbPhaseTransition

open Finset
open SimpleGraph (starGraph connected_starGraph)
open Domains.Biology.Ecology.BirthDeathMoran (fixationProb)
open Domains.Biology.Ecology.MoranPhaseTransition (extinctionProbFrom)
open WantedExt.Biology.Ecology.MoranPhaseTransitionWanted (fixationProb_phase_transition)

example : ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset (Fin (n + 3)),
    S.card ≤ 1 → 1 - Real.exp (-Real.exp (C * Real.log (n + 3) ^ (1 / 3 : ℝ))) ≤
      extinctionProbFrom (starGraph (0 : Fin (n + 3))) (fun _ => 1 / 2) (fun _ => 1) S := by
  obtain ⟨C, hC, N, hN⟩ := fixationProb_phase_transition.1 (1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, N, fun n hn S hS => ?_⟩
  simpa using hN (Fin (n + 3)) (starGraph 0) (connected_starGraph 0)
    (by rw [Fintype.card_fin]; omega) S hS

example : ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Real.exp (C * Real.log (n + 3) ^ (1 / 3 : ℝ)) / (n + 3) ≤
      fixationProb (starGraph (0 : Fin (n + 3))) (fun _ => 2) (fun _ => 1) := by
  obtain ⟨C, hC, N, hN⟩ := fixationProb_phase_transition.2.1 2 (by norm_num)
  refine ⟨C, hC, N, fun n hn => ?_⟩
  simpa using hN (Fin (n + 3)) (starGraph 0) (connected_starGraph 0)
    (by rw [Fintype.card_fin]; omega)

example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    fixationProb (⊤ : SimpleGraph (Fin (n + 2))) (fun _ => 1 / 2) (fun _ => 1) <
      1 / ((n : ℝ) + 2) ^ (2 : ℝ) := by
  obtain ⟨N, hN⟩ := fixationProb_phase_transition.2.2 2 (by norm_num) (1 / 2) (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  simpa using (hN (Fin (n + 2)) ⊤ SimpleGraph.connected_top
    (by simpa using hn.trans (by omega))).1 (by norm_num)

example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    fixationProb (⊤ : SimpleGraph (Fin (n + 2))) (fun _ => 1) (fun _ => 1) = 1 / (n + 2) := by
  obtain ⟨N, hN⟩ := fixationProb_phase_transition.2.2 2 (by norm_num) 1 (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  simpa using (hN (Fin (n + 2)) ⊤ SimpleGraph.connected_top
    (by simpa using hn.trans (by omega))).2.1 rfl

example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Real.log (n + 2) ^ (2 : ℝ) / (n + 2) <
      fixationProb (⊤ : SimpleGraph (Fin (n + 2))) (fun _ => 2) (fun _ => 1) := by
  obtain ⟨N, hN⟩ := fixationProb_phase_transition.2.2 2 (by norm_num) 2 (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  simpa using (hN (Fin (n + 2)) ⊤ SimpleGraph.connected_top
    (by simpa using hn.trans (by omega))).2.2 (by norm_num)

end DomainsTest.Biology.Ecology.MoranPhaseTransitionFixationProbPhaseTransition
