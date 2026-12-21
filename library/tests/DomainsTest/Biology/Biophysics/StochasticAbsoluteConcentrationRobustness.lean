/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.StochasticAbsoluteConcentrationRobustness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for stochastic absolute concentration robustness

The network `A+B → 2B`, `B → A` is conservative, has deficiency one and has a positive
mass-action equilibrium at unit rates. Its two non-terminal complexes are distinct and
ordered. The extinction theorem forces every recurrent state to have no `B`. Both
non-terminal complexes are tested at a recurrent state with positive conserved total;
the enabled state `(1,1)` is not recurrent.

Sources: D. F. Anderson, G. A. Enciso, M. D. Johnston, "Stochastic analysis of biochemical
reaction networks with absolute concentration robustness", J. R. Soc. Interface 11 (2014)
20130943, Section 2 and Theorem 2 (arXiv:1310.3761).
-/

public section

namespace DomainsTest.Biology.Biophysics.StochasticAbsoluteConcentrationRobustness

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted

private def network : ReactionNetwork (Fin 2) (Fin 2) where
  src := ![![1, 1], ![0, 1]]
  prod := ![![0, 2], ![1, 0]]

private def complex (i : Fin 4) : network.complexes :=
  ⟨![![1, 1], ![0, 2], ![0, 1], ![1, 0]] i, by
    fin_cases i
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨1, rfl⟩⟩

private theorem card_complexes : Nat.card network.complexes = 4 := by
  have hi : Function.Injective complex := by
    intro i j h
    have h0 := congrArg (fun z : network.complexes => z.val 0) h
    have h1 := congrArg (fun z : network.complexes => z.val 1) h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | (solve | norm_num [complex] at h0) | (solve | norm_num [complex] at h1)
  have hs : Function.Surjective complex := by
    rintro ⟨y, hy⟩
    rcases hy with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · fin_cases r
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    · fin_cases r
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
  simpa using (Nat.card_congr (Equiv.ofBijective complex ⟨hi, hs⟩)).symm

private theorem edge_total {u v : network.complexes} (h : network.linkageGraph.Adj u v) :
    u.val 0 + u.val 1 = v.val 0 + v.val 1 := by
  rcases h with ⟨_, ⟨r, hr, ht⟩ | ⟨r, hr, ht⟩⟩
  · rw [← hr, ← ht]
    fin_cases r <;> decide
  · rw [← hr, ← ht]
    fin_cases r <;> decide

private theorem path_total {u v : network.complexes} (h : network.linkageGraph.Reachable u v) :
    u.val 0 + u.val 1 = v.val 0 + v.val 1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hedge _ ih => exact (edge_total hedge).trans ih

private def component (r : Fin 2) : network.linkageGraph.ConnectedComponent :=
  network.linkageGraph.connectedComponentMk ⟨network.src r, Or.inl ⟨r, rfl⟩⟩

private theorem reaction_adj (r : Fin 2) : network.linkageGraph.Adj
    ⟨network.src r, Or.inl ⟨r, rfl⟩⟩ ⟨network.prod r, Or.inr ⟨r, rfl⟩⟩ := by
  refine ⟨?_, Or.inl ⟨r, rfl, rfl⟩⟩
  intro h
  have h0 := congrArg (fun z : network.complexes => z.val 0) h
  fin_cases r <;> norm_num [network] at h0

private theorem card_components : network.numLinkageClasses = 2 := by
  have hi : Function.Injective component := by
    intro i j h
    have ht := path_total (SimpleGraph.ConnectedComponent.exact h)
    fin_cases i <;> fin_cases j <;> first | rfl | (solve | norm_num [network] at ht)
  have hs : Function.Surjective component := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h y =>
      rcases y with ⟨y, hy⟩
      rcases hy with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r, rfl⟩
      · exact ⟨r, SimpleGraph.ConnectedComponent.sound (reaction_adj r).reachable⟩
  simpa only [ReactionNetwork.numLinkageClasses, Nat.card_fin] using
    (Nat.card_congr (Equiv.ofBijective component ⟨hi, hs⟩)).symm

private theorem stoichiometric_finrank : Module.finrank ℝ network.stoichiometricSubspace = 1 := by
  let d : Fin 2 → ℝ := ![-1, 1]
  have h0 : (fun i => (network.prod 0 i : ℝ) - network.src 0 i) = d := by
    funext i
    fin_cases i <;> norm_num [network, d]
  have h1 : (fun i => (network.prod 1 i : ℝ) - network.src 1 i) = -d := by
    funext i
    fin_cases i <;> norm_num [network, d]
  have hspan : network.stoichiometricSubspace = Submodule.span ℝ {d} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨r, rfl⟩
      fin_cases r
      · change (fun i => (network.prod 0 i : ℝ) - network.src 0 i) ∈ _
        rw [h0]
        exact Submodule.subset_span (Set.mem_singleton d)
      · change (fun i => (network.prod 1 i : ℝ) - network.src 1 i) ∈ _
        rw [h1]
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton d))
    · apply Submodule.span_le.mpr
      rintro v rfl
      exact Submodule.subset_span ⟨0, h0⟩
  rw [hspan]
  apply finrank_span_singleton
  intro h
  have hi := congrFun h 0
  norm_num [d] at hi

private theorem deficiency_one : network.deficiency = 1 := by
  rw [ReactionNetwork.deficiency, card_complexes, card_components, stoichiometric_finrank]
  norm_num

private theorem conservative : IsConservative network := by
  refine ⟨![1, 1], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro r
    fin_cases r <;> norm_num [network, Fin.sum_univ_two]

private theorem positive_equilibrium : ∃ k : Fin 2 → ℝ, (∀ r, 0 < k r) ∧
    ∃ c : Fin 2 → ℝ, (∀ s, 0 < c s) ∧ network.massActionField k c = 0 := by
  refine ⟨![1, 1], ?_, ![1, 1], ?_, ?_⟩
  · intro r
    fin_cases r <;> norm_num
  · intro s
    fin_cases s <;> norm_num
  · funext s
    fin_cases s <;> norm_num [ReactionNetwork.massActionField, network, Fin.sum_univ_two,
      Fin.prod_univ_two]

private theorem no_return (u v : Fin 2 → ℕ) (hne : u ≠ v)
    (hs : ∀ r, network.src r ≠ u) : ¬ Relation.ReflTransGen network.Reacts u v := by
  intro h
  rcases h.cases_head with he | ⟨_, ⟨r, hr, _⟩, _⟩
  · exact hne he
  · exact hs r hr

private theorem first_nonterminal : IsNonTerminal network ![1, 1] := by
  refine ⟨Or.inl ⟨0, rfl⟩, ?_⟩
  intro ht
  exact no_return ![0, 2] ![1, 1] (by decide) (by intro r; fin_cases r <;> decide)
    (ht _ (Relation.ReflTransGen.single ⟨0, rfl, rfl⟩))

private theorem second_nonterminal : IsNonTerminal network ![0, 1] := by
  refine ⟨Or.inl ⟨1, rfl⟩, ?_⟩
  intro ht
  exact no_return ![1, 0] ![0, 1] (by decide) (by intro r; fin_cases r <;> decide)
    (ht _ (Relation.ReflTransGen.single ⟨1, rfl, rfl⟩))

private theorem recurrent_has_no_B {x : Fin 2 → ℕ} (hx : IsRecurrent network x) : x 1 = 0 := by
  have h := isTurnedOff_of_isRecurrent network conservative deficiency_one positive_equilibrium
    first_nonterminal second_nonterminal (by decide) (by decide) hx second_nonterminal
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · simp at hi
  · simpa using hi

private theorem boundary_recurrent (n : ℕ) : IsRecurrent network ![n, 0] := by
  intro z hz
  rcases hz.cases_head with rfl | ⟨_, ⟨r, hen, _⟩, _⟩
  · exact Relation.ReflTransGen.refl
  · have h1 := hen 1
    fin_cases r <;> norm_num [network] at h1

example : IsTurnedOff (![1, 1] : Fin 2 → ℕ) ![3, 0] :=
  isTurnedOff_of_isRecurrent network conservative deficiency_one positive_equilibrium
    first_nonterminal second_nonterminal (by decide) (by decide) (boundary_recurrent 3)
    first_nonterminal

example : IsTurnedOff (![0, 1] : Fin 2 → ℕ) ![3, 0] :=
  isTurnedOff_of_isRecurrent network conservative deficiency_one positive_equilibrium
    first_nonterminal second_nonterminal (by decide) (by decide) (boundary_recurrent 3)
    second_nonterminal

example : ¬ IsRecurrent network ![1, 1] := by
  intro h
  have hb := recurrent_has_no_B h
  norm_num at hb

example : ¬ IsTurnedOff (![1, 1] : Fin 2 → ℕ) ![1, 1] := by
  simp [IsTurnedOff]

example : ¬ IsTurnedOff (![0, 1] : Fin 2 → ℕ) ![1, 1] := by
  simp [IsTurnedOff, Fin.exists_fin_two]

end DomainsTest.Biology.Biophysics.StochasticAbsoluteConcentrationRobustness
