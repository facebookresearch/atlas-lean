/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.GallagerHumbletSpira
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the Gallager–Humblet–Spira fragment model

On the triangle with weights 1, 2 and 3 on the edges 01, 12 and 02, the two level-0 fragments
`{0}` and `{1}` merge along 01 into a level-1 fragment, which then absorbs the level-0 fragment
`{2}` along 12. The resulting state has halted, and `invariants_and_progress` identifies its
branch graph as the unique minimum spanning tree, which leaves out the heaviest edge 02.
-/

open SimpleGraph

namespace Cslib.Distributed.GallagerHumbletSpira.Tests

open Cslib.Algorithms.Lean.MinimumSpanningTree

private abbrev K3 := completeGraph (Fin 3)

private def w3 (e : K3.edgeSet) : ℝ :=
  if e.val = s(0, 1) then 1 else if e.val = s(1, 2) then 2 else 3

private lemma w3_injective : Function.Injective w3 := by
  rintro ⟨e, he⟩ ⟨f, hf⟩ h
  apply Subtype.ext
  induction e using Sym2.ind with
  | mk a b =>
    induction f using Sym2.ind with
    | mk c d =>
      have hab : a ≠ b := he
      have hcd : c ≠ d := hf
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        first
        | exact absurd rfl hab
        | exact absurd rfl hcd
        | rfl
        | exact Sym2.eq_swap
        | norm_num [w3, Sym2.eq_iff] at h

private lemma adj (a b : Fin 3) (h : a ≠ b := by decide) : K3.Adj a b := h

-- Initially every vertex is a level-zero singleton fragment, so the triangle has not halted.
private lemma fragment_initial (u : Fin 3) : (initial K3).fragment u = {u} := by
  ext v
  exact reachable_bot.trans eq_comm

private lemma not_halted_initial : ¬(initial K3).Halted := fun h ↦ by
  have h01 := h.preconnected 0 1
  rw [initial, reachable_bot] at h01
  exact absurd h01 (by decide)

-- The singleton graph, by contrast, is halted from the start.
example : (initial (⊥ : SimpleGraph (Fin 1))).Halted := Connected.of_subsingleton

private lemma moe_initial_zero : IsMinimumOutgoingEdge w3 ((initial K3).fragment 0)
    ⟨s(0, 1), adj 0 1⟩ := by
  rw [fragment_initial, isMinimumOutgoingEdge_mk_iff]
  refine ⟨connected_top, by decide, fun a b hab ha hb ↦ ?_⟩
  rw [Set.mem_singleton_iff] at ha hb
  subst ha
  fin_cases b <;> first | exact absurd rfl hb | norm_num [w3, Sym2.eq_iff]

private lemma moe_initial_one : IsMinimumOutgoingEdge w3 ((initial K3).fragment 1)
    ⟨s(0, 1), adj 0 1⟩ := by
  rw [fragment_initial, isMinimumOutgoingEdge_mk_iff]
  refine ⟨connected_top, by decide, fun a b hab ha hb ↦ ?_⟩
  rw [Set.mem_singleton_iff] at ha hb
  subst ha
  fin_cases b <;> first | exact absurd rfl hb | norm_num [w3, Sym2.eq_iff]

-- The level-0 fragments `{0}` and `{1}` share their lightest outgoing edge 01, so they merge.
private lemma canJoin_initial : CanJoin w3 (initial K3) 0 1 (adj 0 1) := by
  refine ⟨not_halted_initial, ?_, Set.notMem_empty _, moe_initial_zero,
    Or.inr ⟨rfl, moe_initial_one⟩⟩
  rw [initial, reachable_bot]
  decide

-- Edge 02 is heavier than 01, so it is no minimum-weight outgoing edge of `{0}`.
example : ¬CanJoin w3 (initial K3) 0 2 (adj 0 2) := by
  rintro ⟨-, -, -, hmoe, -⟩
  have hle := ((isMinimumOutgoingEdge_mk_iff _).mp hmoe).2.2 0 1 (adj 0 1)
    (by rw [fragment_initial]; rfl) (by rw [fragment_initial]; decide)
  norm_num [w3, Sym2.eq_iff] at hle

private noncomputable abbrev s₁ : State K3 := join (initial K3) 0 1

private lemma s₁_branch : s₁.branch = ⊥ ⊔ edge 0 1 := rfl

-- After the merge, vertex 2 is still isolated.
private lemma fragment_s₁_two : s₁.fragment 2 = {2} := by
  ext v
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [Set.mem_singleton_iff.mp h]; exact Reachable.refl _⟩
  by_contra hv
  refine not_reachable_of_neighborSet_left_eq_empty (Ne.symm hv) ?_ h
  ext x
  simp only [s₁_branch, mem_neighborSet, sup_adj, bot_adj, edge_adj, false_or,
    Set.mem_empty_iff_false, iff_false]
  fin_cases x <;> decide

private lemma two_notMem : (2 : Fin 3) ∉ (initial K3).fragment 0 ∪ (initial K3).fragment 1 := by
  rw [fragment_initial, fragment_initial]
  decide

-- The merged fragment has level 1, and the singleton `{2}` keeps level 0.
private lemma level_s₁ : s₁.level 1 = 1 ∧ s₁.level 2 = 0 := by
  show (join (initial K3) 0 1).level 1 = 1 ∧ (join (initial K3) 0 1).level 2 = 0
  unfold join
  dsimp only
  rw [ite_eq_left (show (1 : Fin 3) ∈ (initial K3).fragment 0 ∪ (initial K3).fragment 1 from
      Or.inr (Reachable.refl _)),
    ite_eq_left (show (initial K3).level 0 = (initial K3).level 1 from rfl),
    ite_eq_right two_notMem]
  exact ⟨rfl, rfl⟩

private lemma not_halted_s₁ : ¬s₁.Halted := fun h ↦ by
  have h20 : (0 : Fin 3) ∈ s₁.fragment 2 := h.preconnected 2 0
  rw [fragment_s₁_two] at h20
  exact absurd h20 (by decide)

-- The level-0 fragment `{2}` is absorbed into the level-1 fragment along its lightest edge 21.
private lemma canJoin_s₁ : CanJoin w3 s₁ 2 1 (adj 2 1) := by
  refine ⟨not_halted_s₁, fun h ↦ ?_, Set.notMem_empty _, ?_, Or.inl ?_⟩
  · have h' : (1 : Fin 3) ∈ s₁.fragment 2 := h
    rw [fragment_s₁_two] at h'
    exact absurd h' (by decide)
  · rw [fragment_s₁_two, isMinimumOutgoingEdge_mk_iff]
    refine ⟨connected_top, by decide, fun a b hab ha hb ↦ ?_⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha
    fin_cases b <;> first | exact absurd rfl hb | norm_num [w3, Sym2.eq_iff]
  · rw [level_s₁.1, level_s₁.2]
    exact Nat.zero_lt_one

private noncomputable abbrev s₂ : State K3 := join s₁ 2 1

private lemma reachable_s₂ : Reachable w3 s₂ :=
  .tail (.tail .refl ⟨0, 0, 1, adj 0 1, Reachable.refl _, .inr ⟨canJoin_initial, rfl⟩⟩)
    ⟨2, 2, 1, adj 2 1, Reachable.refl _, .inr ⟨canJoin_s₁, rfl⟩⟩

-- The branch edges 01 and 21 connect the triangle, so the run has halted.
private lemma halted_s₂ : s₂.Halted := by
  have h01 : s₂.branch.Adj 0 1 := by
    change ((⊥ ⊔ edge 0 1) ⊔ edge 2 1).Adj 0 1
    simp [edge_adj]
  have h21 : s₂.branch.Adj 2 1 := by
    change ((⊥ ⊔ edge 0 1) ⊔ edge 2 1).Adj 2 1
    simp [edge_adj]
  have hreach (v : Fin 3) : s₂.branch.Reachable 1 v := by
    fin_cases v
    · exact h01.reachable.symm
    · exact Reachable.refl _
    · exact h21.reachable.symm
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

-- The theorem identifies the halted branch graph as the unique minimum spanning tree.
example : IsMinimumSpanningTree w3 s₂.branch ∧
    ∀ U : SimpleGraph (Fin 3), IsMinimumSpanningTree w3 U → U = s₂.branch := by
  obtain ⟨T, hT, huniq, hinv, -⟩ := invariants_and_progress K3 w3 connected_top w3_injective
  rw [(hinv s₂ reachable_s₂).2.2.2.2.2.2.2.2.1 halted_s₂]
  exact ⟨hT, huniq⟩

-- In particular the heaviest edge 02 lies in no minimum spanning tree.
example (U : SimpleGraph (Fin 3)) (hU : IsMinimumSpanningTree w3 U) : ¬U.Adj 0 2 := by
  obtain ⟨T, -, huniq, hinv, -⟩ := invariants_and_progress K3 w3 connected_top w3_injective
  rw [huniq U hU, ← (hinv s₂ reachable_s₂).2.2.2.2.2.2.2.2.1 halted_s₂]
  change ¬((⊥ ⊔ edge 0 1) ⊔ edge 2 1).Adj 0 2
  simp [edge_adj]

-- Levels stay within the logarithmic bound: here `Nat.log 2 3 = 1`.
example (s : State K3) (hs : Reachable w3 s) (u : Fin 3) : s.level u ≤ 1 := by
  obtain ⟨T, -, -, hinv, -⟩ := invariants_and_progress K3 w3 connected_top w3_injective
  have hlog : Nat.log 2 3 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have h := (hinv s hs).2.2.2.2.2.2.1 u
  rwa [Fintype.card_fin, hlog] at h

end Cslib.Distributed.GallagerHumbletSpira.Tests
