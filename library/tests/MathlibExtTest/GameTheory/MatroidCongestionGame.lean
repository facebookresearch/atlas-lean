/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MatroidCongestionGame
import MathlibExt.GameTheory.CongestionGameSingleton
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for best-response dynamics in matroid congestion games.

* The rank-one uniform matroid on `Fin (m + 1)`, whose bases are the singletons, makes every
  singleton congestion game (`CongestionGame.singleton`), in which each player picks one
  resource, a matroid congestion game; `bestResponse_convergence` with `rk = 1` then bounds its
  best-response sequences by `n² (m + 1)` moves.
* On two links whose delay is the load, with two players: from both players on link `0`, player
  `0`'s move to link `1` is a best-response move, hence an improving move; the result is a pure
  Nash equilibrium, from which no best-response move starts, not even the move that changes
  nothing; and every best-response sequence has at most `n² rk = 4` moves.
* On three links with delays `3`, `2` and `1` and one player, the move from link `0` to link `1`
  is an improving move but not a best-response move.
* One player with no strategies and the free matroid on `ℕ` make no matroid congestion game, as
  the matroid's only base, `ℕ` itself, is the resource set of no strategy.
* The family `{{0, 1}, {2}}` on `Fin 3` is a nonempty anti-chain that is the set of bases of no
  matroid, so it meets the hypotheses of
  `WantedExt.GameTheory.MatroidCongestionGameWanted.exists_exponential_bestResponse_sequence`. -/

@[expose] public section

open Finset MathlibExt.GameTheory.PotentialGame

namespace MathlibExtTest.GameTheory.MatroidCongestionGame

/- The rank-one uniform matroid on `Fin (m + 1)`: its bases are the singletons. -/
private noncomputable def singletons (m : ℕ) : Matroid (Fin (m + 1)) :=
  Matroid.ofIsBaseOfFinite Set.finite_univ (fun X => ∃ x, X = {x}) ⟨{0}, 0, rfl⟩
    (by
      rintro X Y ⟨x, rfl⟩ ⟨y, rfl⟩ a ⟨ha, hay⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      have hay' : a ≠ y := fun h => hay (h ▸ rfl)
      exact ⟨y, ⟨rfl, fun h => hay' (Set.mem_singleton_iff.1 h).symm⟩, y, by simp⟩)
    (fun _ _ => Set.subset_univ _)

private theorem singletons_isBase {m : ℕ} (B : Finset (Fin (m + 1))) :
    (singletons m).IsBase (B : Set (Fin (m + 1))) ↔ ∃ x, B = {x} := by
  change (∃ x, (B : Set (Fin (m + 1))) = {x}) ↔ ∃ x, B = {x}
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, Finset.coe_eq_singleton.1 hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by simp⟩

private theorem singletons_eRank (m : ℕ) : (singletons m).eRank ≤ (1 : ℕ) := by
  have h := ((singletons_isBase (m := m) {0}).2 ⟨0, rfl⟩).encard_eq_eRank
  rw [← h]
  simp

private theorem singleton_isMatroidGame {ι : Type*} [DecidableEq ι] {m : ℕ}
    (d : Fin (m + 1) → ℕ → ℝ) :
    (CongestionGame.singleton (ι := ι) d).IsMatroidGame fun _ => singletons m := by
  intro i B
  change (∃ x, B = {x}) ↔ _
  simp only [CongestionGame.uses_singleton, Finset.coe_singleton]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩

/-- Singleton congestion games are matroid congestion games of rank one, so their
best-response sequences have at most `n² (m + 1)` moves on `m + 1` resources. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (d : Fin (m + 1) → ℕ → ℝ) (L : ℕ)
    (s : ℕ → ι → Fin (m + 1))
    (hs : ∀ j < L, BestResponseMove (CongestionGame.singleton d).cost (s (j + 1)) (s j)) :
    L ≤ Fintype.card ι ^ 2 * (m + 1) := by
  have := ((singleton_isMatroidGame d).bestResponse_convergence fun _ => singletons_eRank m).1
    L s hs
  simpa using this

/-- One player with no strategies and the free matroid on `ℕ`, whose only base is `ℕ` itself,
make no matroid congestion game: no strategy uses that base. -/
example : ¬ (⟨fun _ e => e.elim, fun _ _ => 0⟩ : CongestionGame Unit ℕ fun _ => Empty).IsMatroidGame
    fun _ => Matroid.freeOn Set.univ := by
  intro h
  obtain ⟨a, -⟩ := (h () Set.univ).1 (Matroid.freeOn_isBase_iff.2 rfl)
  exact a.elim

/- Two players each pick one of two links, and a link used by `k` players has delay `k`. -/
private noncomputable def twoLinks : CongestionGame (Fin 2) (Fin 2) (fun _ => Fin 2) :=
  CongestionGame.singleton fun _ k => (k : ℝ)

/- Both players on link `0`, and player `0` moved to link `1`. -/
private def start : Fin 2 → Fin 2 := fun _ => 0

private def moved : Fin 2 → Fin 2 := Function.update start 0 1

/- A player's cost is the number of players on its link. -/
private theorem twoLinks_cost (i : Fin 2) (s : Fin 2 → Fin 2) :
    twoLinks.cost i s = (#{j | s j = s i} : ℝ) := by
  simp [twoLinks, CongestionGame.cost_singleton]

/- Player `0`'s move from link `0` to link `1` is a best-response move. -/
private theorem bestResponseMove_start : BestResponseMove twoLinks.cost moved start := by
  have h : #{j | moved j = moved 0} < #{j | start j = start 0} ∧
      ∀ b : Fin 2, #{j | moved j = moved 0} ≤
        #{j | Function.update start 0 b j = Function.update start 0 b 0} := by
    decide
  refine ⟨0, 1, rfl, ?_, fun b => ?_⟩
  · rw [twoLinks_cost, twoLinks_cost]
    exact_mod_cast h.1
  · rw [twoLinks_cost, twoLinks_cost]
    exact_mod_cast h.2 b

-- It is in particular a strictly improving move.
example : ImprovingMove twoLinks.cost moved start := bestResponseMove_start.improvingMove

/-- The players on different links form a pure Nash equilibrium: moving to the other link
doubles a player's delay. -/
example : IsPureNash twoLinks.cost moved := by
  intro i b
  have h : ∀ i b : Fin 2, #{j | moved j = moved i} ≤
      #{j | Function.update moved i b j = Function.update moved i b i} := by
    decide
  rw [twoLinks_cost, twoLinks_cost]
  exact_mod_cast h i b

/-- No best-response move starts at the equilibrium: a player who keeps its link does not
strictly lower its cost. -/
example (t : Fin 2 → Fin 2) : ¬ BestResponseMove twoLinks.cost t moved := by
  rintro ⟨i, a, rfl, hlt, -⟩
  have h : ∀ i a : Fin 2, #{j | moved j = moved i} ≤
      #{j | Function.update moved i a j = Function.update moved i a i} := by
    decide
  rw [twoLinks_cost, twoLinks_cost] at hlt
  have := h i a
  have : (#{j | moved j = moved i} : ℝ) ≤
      #{j | Function.update moved i a j = Function.update moved i a i} := by
    exact_mod_cast this
  linarith

/-- With two players, two links and identical delays, every best-response sequence has at
most `n² rk = 4` moves. -/
example (L : ℕ) (s : ℕ → Fin 2 → Fin 2)
    (hs : ∀ j < L, BestResponseMove twoLinks.cost (s (j + 1)) (s j)) : L ≤ 4 := by
  have hM := singleton_isMatroidGame (ι := Fin 2) (m := 1) fun _ k => (k : ℝ)
  have := (hM.bestResponse_convergence fun _ => singletons_eRank 1).2.1 (fun _ _ => rfl) L s hs
  simpa using this

/- One player and three links with delays `3`, `2` and `1`, whatever the load. -/
private noncomputable def threeLinks : CongestionGame (Fin 1) (Fin 3) (fun _ => Fin 3) :=
  CongestionGame.singleton fun e _ => (![3, 2, 1] e : ℝ)

private theorem threeLinks_cost (x : Fin 1 → Fin 3) :
    threeLinks.cost 0 x = (![3, 2, 1] (x 0) : ℝ) := by
  simp [threeLinks, CongestionGame.cost_singleton]

/-- Moving from link `0` to link `1` lowers the cost from `3` to `2`, but it is no best-response
move: link `2` costs `1`. -/
example : ImprovingMove threeLinks.cost (Function.update (fun _ => 0) 0 1) (fun _ => 0) ∧
    ¬ BestResponseMove threeLinks.cost (Function.update (fun _ => 0) 0 1) (fun _ => 0) := by
  refine ⟨⟨0, 1, rfl, ?_⟩, ?_⟩
  · rw [threeLinks_cost, threeLinks_cost]
    norm_num
  · rintro ⟨i, a, ht, -, hbest⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hb := hbest 2
    rw [threeLinks_cost, threeLinks_cost] at hb
    norm_num at hb

/-- The family `{{0, 1}, {2}}` on `Fin 3` is a nonempty anti-chain that is the set of bases of
no matroid, since two of its sets have different sizes. -/
example : let F : Finset (Finset (Fin 3)) := {{0, 1}, {2}}
    F.Nonempty ∧ IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 3))) ∧
      ¬ ∃ M : Matroid (Fin 3), ∀ B : Finset (Fin 3), M.IsBase (B : Set (Fin 3)) ↔ B ∈ F := by
  intro F
  refine ⟨⟨{2}, by simp [F]⟩, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  · rintro ⟨M, hM⟩
    have h1 := (hM {0, 1}).2 (by simp [F])
    have h2 := (hM {2}).2 (by simp [F])
    have := h1.encard_eq_encard_of_isBase h2
    simp [Set.encard_pair] at this

end MathlibExtTest.GameTheory.MatroidCongestionGame
