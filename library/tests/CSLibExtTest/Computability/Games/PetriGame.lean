/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.PetriGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for Petri games

The net of `game S` has one token, on the place `0`. The transition `false` moves it to the place
`1` and the transition `true` to the place `2`, which must not be marked. The system places are
those in `S`.

If the place `0` belongs to the system, then the branching process that only has the transition to
the place `1` is a winning strategy. If it belongs to the environment, a strategy cannot refuse
the transition to the place `2`, and the game has no winning strategy.
-/

namespace Cslib.PetriGameTest

open PetriNet Function
open PlaceTransitionNet (Marking)

private def net : PetriNet (Fin 3) Bool where
  pre _ := {0}
  post t := if t then {2} else {1}
  initial := {0}
  pre_nonempty _ := Finset.singleton_nonempty _

private theorem net_tokens {M : Marking (Fin 3)} (hM : net.Reachable M) :
    M 0 + M 1 + M 2 = 1 := by
  refine hM.induction (motive := fun M => M 0 + M 1 + M 2 = 1) ?_ fun M t M' h ih => ?_
  · simp [initialMarking, net]
  · have h0 : 0 < M 0 := h.1 0 (by simp [net])
    have h1 := h.2 0
    have h2 := h.2 1
    have h3 := h.2 2
    cases t <;> simp [input, output, net] at h1 h2 h3 <;> omega

private def game (S : Set (Fin 3)) : PetriGame (Fin 3) Bool where
  toPetriNet := net
  finite_places := inferInstance
  finite_transitions := inferInstance
  isSafe M hM p := by
    have := net_tokens hM
    fin_cases p <;> simp <;> omega
  system := S
  bad := {{2}}

example (S : Set (Fin 3)) : (game S).IsKPlayer 1 := fun M hM => by
  rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three]
  exact (net_tokens hM).le

example (S : Set (Fin 3)) : (game S).IsLocalSafety := fun _ hb => ⟨2, hb⟩

private def strategyNet : PetriNet Bool Unit where
  pre _ := {false}
  post _ := {true}
  initial := {false}
  pre_nonempty _ := Finset.singleton_nonempty _

private def strategy (S : Set (Fin 3)) : BranchingProcess (game S).toPetriNet Bool Unit where
  net := strategyNet
  proj :=
    { onPlaces := fun p => if p then 1 else 0
      onTransitions := fun _ => false
      bijOn_pre := fun _ => by simp [strategyNet, game, net]
      bijOn_post := fun _ => by simp [strategyNet, game, net]
      bijOn_initial := by simp [strategyNet, game, net] }
  isOccurrenceNet := by
    obtain ⟨h₁, h₂⟩ := acyclic_and_finite_causalPast_of_rank (N := strategyNet)
      (fun p => Set.toFinite _) (fun x => x.elim (fun p => if p then 2 else 0) fun _ => 1) (by
        rintro (p | t) (q | s) h
        · exact h.elim
        · obtain rfl : p = false := by simpa [Flow, strategyNet] using h
          simp
        · obtain rfl : q = true := by simpa [Flow, strategyNet] using h
          simp
        · exact h.elim)
    refine ⟨h₁, h₂, fun _ _ _ _ _ => rfl, fun _ ⟨_, _, h, _⟩ => h rfl, ?_⟩
    ext p
    cases p <;> simp [placePre, strategyNet, Set.eq_empty_iff_forall_notMem]
  eq_of_pre_eq _ _ _ _ := rfl

private theorem isWinningStrategy_strategy : (game {0}).IsWinningStrategy (strategy {0}) where
  justified_refusal C t _ hC hno := by
    have hC' : ∀ p ∈ C, p = false := by
      intro p hp
      have : (strategy {0}).proj.onPlaces p ∈ ((game {0}).pre t : Set (Fin 3)) :=
        hC ▸ Set.mem_image_of_mem _ hp
      cases p <;> simp_all [strategy, game, net]
    have h0 : false ∈ C := by
      obtain ⟨p, hp, -⟩ : (0 : Fin 3) ∈ (strategy {0}).proj.onPlaces '' C := by
        rw [hC]
        simp [game, net]
      exact hC' p hp ▸ hp
    cases t with
    | false =>
      refine (hno ⟨(), rfl, ?_⟩).elim
      ext p
      simpa [strategy, strategyNet] using ⟨fun h => h ▸ h0, hC' p⟩
    | true => exact ⟨false, h0, by simp [strategy, game], by simp [strategy]⟩
  safety M _ b hb h := by
    obtain rfl : b = {2} := hb
    have h2 := Nat.pos_of_ne_zero (h (Set.mem_singleton (2 : Fin 3)))
    rw [Hom.mapMarking_pos_iff _ (Set.toFinite _)] at h2
    obtain ⟨p, hp, -⟩ := h2
    cases p <;> simp [strategy] at hp
  determinism _ _ _ _ _ _ _ _ _ := rfl
  deadlock_avoidance M _ := by
    rintro ⟨t, ht⟩
    have h0 := ht 0 (by simp [game, net])
    rw [Hom.mapMarking_pos_iff _ (Set.toFinite _)] at h0
    obtain ⟨p, hp, hMp⟩ := h0
    refine ⟨(), fun q hq => ?_⟩
    obtain rfl : q = false := by simpa [strategy, strategyNet] using hq
    cases p
    · exact hMp
    · simp [strategy] at hp

example : (game {0}).HasWinningStrategy := isWinningStrategy_strategy.hasWinningStrategy

example : ¬(game ∅).HasWinningStrategy := by
  rintro ⟨P, T, σ, hσ⟩
  obtain ⟨p, hp, hp0⟩ := σ.proj.bijOn_initial.surjOn (show (0 : Fin 3) ∈ net.initial from rfl)
  by_cases h : ∃ t, σ.proj.onTransitions t = true ∧ (σ.net.pre t : Set P) = {p}
  · obtain ⟨t, ht, htp⟩ := h
    have hen : σ.net.Enabled σ.net.initialMarking t := fun q hq => by
      obtain rfl : q = p := by simpa [htp] using Finset.mem_coe.2 hq
      simp [initialMarking, hp]
    have hM := σ.net.reachable_initialMarking.tr ⟨hen, fun _ => rfl⟩
    obtain ⟨q, hq, hq2⟩ := (σ.proj.bijOn_post t).surjOn
      (show (2 : Fin 3) ∈ ((game ∅).post (σ.proj.onTransitions t) : Set (Fin 3)) by
        simp [ht, game, net])
    have hout : σ.net.output t q = 1 := by simp [output, Finset.mem_coe.1 hq]
    have h0 := hσ.mapMarking_eq_zero (p := 2) rfl hM
    have hpos := (σ.proj.mapMarking_pos_iff (PetriGame.finite_support_of_reachable hM) 2).2
      ⟨q, hq2, by simp [hout]⟩
    omega
  · obtain ⟨q, -, hq, -⟩ := hσ.justified_refusal {p} true (Set.pairwise_singleton _ _)
      (by simp [hp0, game, net]) h
    exact hq

end Cslib.PetriGameTest
