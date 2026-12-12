/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.Partrec
public import MathlibExt.SetTheory.Determinacy.GaleStewart

/-!
# Finite games with a computable winning function

Two players alternately choose natural numbers, player I first. After a prescribed positive
number of moves, a computable function of that finite history names the winner. There are
finitely many turns, not finitely many possible moves per turn.

We compare the finite winning conditions with their Gale–Stewart counterparts. The resulting
payoff set is open, so exactly one player has a winning strategy. This is a determinacy
statement, not an algorithm for deciding the winner from a game description.

## References

* B. Poonen, *Undecidable problems: a sampler*, in *Interpreting Gödel: Critical Essays*,
  [arXiv:1204.0299v2](https://arxiv.org/abs/1204.0299v2), §14.1 (abstract games and Kalmár's
  determinacy theorem). Here determinacy follows from the open-payoff Gale–Stewart theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory

open MathlibExt.SetTheory.Determinacy

/-- A game of perfect information with a fixed positive number of alternating natural-number
moves, player I first. Its computable winning function on the full finite play returns `true`
for a win by player I and `false` for a win by player II. -/
structure FiniteComputableGame where
  /-- The total number of turns. -/
  moves : ℕ
  /-- At least one move is played. -/
  moves_pos : 0 < moves
  /-- The winner as a function of exactly `moves` ordered choices. -/
  winner : (Fin moves → ℕ) → Bool
  /-- The winning function is computable in the finite-vector encoding. -/
  winner_computable : Computable winner

namespace FiniteComputableGame

/-- The payoff for player I in the infinite game determined by a finite winning function. -/
def payoff (G : FiniteComputableGame) : Set (ℕ → ℕ) :=
  {s | G.winner (fun i ↦ s i.val) = true}

/-- Membership in the payoff set depends only on the first `G.moves` entries. -/
theorem mem_payoff_iff_of_agree (G : FiniteComputableGame) {s t : ℕ → ℕ}
    (h : ∀ i < G.moves, s i = t i) : s ∈ G.payoff ↔ t ∈ G.payoff := by
  have hp : (fun i : Fin G.moves ↦ s i.val) = fun i ↦ t i.val := funext fun i ↦ h i i.isLt
  change G.winner (fun i ↦ s i.val) = true ↔ G.winner (fun i ↦ t i.val) = true
  rw [hp]

/-- Player I's payoff set is the union of the cylinders of its winning prefixes. -/
theorem payoff_eq_iUnion_cylinder (G : FiniteComputableGame) :
    G.payoff = ⋃ s : G.payoff, PiNat.cylinder s.val G.moves := by
  ext s
  constructor
  · intro hs
    exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, PiNat.self_mem_cylinder _ _⟩
  · intro hs
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hs
    exact (G.mem_payoff_iff_of_agree (PiNat.mem_cylinder_iff.mp ht)).2 t.property

/-- The payoff set of the finite game is open in the topology of infinite plays. -/
theorem isOpen_payoff (G : FiniteComputableGame) : IsOpen G.payoff := by
  rw [G.payoff_eq_iUnion_cylinder]
  exact isOpen_iUnion fun s ↦ PiNat.isOpen_cylinder (fun _ ↦ ℕ) s.val G.moves

/-- A strategy is followed at the turns of parity `k` before the game ends, with `k = 0` for
player I and `k = 1` for player II. An infinite sequence is used only to supply its prefix. -/
def FollowsBefore (G : FiniteComputableGame) (k : ℕ) (σ : List ℕ → ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ n < G.moves, n % 2 = k → s n = σ (history s n)

/-- Player I has a winning strategy in the finite game. -/
def FirstWins (G : FiniteComputableGame) : Prop :=
  ∃ σ : List ℕ → ℕ, ∀ s, G.FollowsBefore 0 σ s → s ∈ G.payoff

/-- Player II has a winning strategy in the finite game. -/
def SecondWins (G : FiniteComputableGame) : Prop :=
  ∃ τ : List ℕ → ℕ, ∀ s, G.FollowsBefore 1 τ s → s ∉ G.payoff

private theorem play_agrees_before (G : FiniteComputableGame) {σ τ : List ℕ → ℕ} {s : ℕ → ℕ}
    (hI : G.FollowsBefore 0 σ s) (hII : G.FollowsBefore 1 τ s) :
    ∀ n < G.moves, play σ τ n = s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hh : history (play σ τ) n = history s n :=
      history_eq_history_iff.2 fun j hj ↦ ih j hj (hj.trans hn)
    rw [play_eq, hh]
    by_cases hk : n % 2 = 0
    · simpa [hk] using (hI n hn hk).symm
    · simpa [hk] using (hII n hn (by omega)).symm

/-- The finite winning condition for player I agrees with the Gale–Stewart winning condition.
To restrict an infinite winning strategy, extend a finite play that follows it by choosing an
opponent that reproduces the prescribed finite moves. -/
theorem firstWins_iff_iWins (G : FiniteComputableGame) : G.FirstWins ↔ IWins G.payoff := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, fun s hs ↦ hσ s (fun n _ hn ↦ hs n hn)⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun s hs ↦ ?_⟩
    let τ : List ℕ → ℕ := fun l ↦ s l.length
    have h : ∀ n < G.moves, play σ τ n = s n :=
      G.play_agrees_before hs (fun n _ _ ↦ by simp [τ, length_history])
    exact (G.mem_payoff_iff_of_agree h).1 (hσ _ (followsI_play σ τ))

/-- The finite winning condition for player II agrees with the Gale–Stewart winning condition. -/
theorem secondWins_iff_iiWins (G : FiniteComputableGame) : G.SecondWins ↔ IIWins G.payoff := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ, fun s hs ↦ hτ s (fun n _ hn ↦ hs n hn)⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨τ, fun s hs hmem ↦ ?_⟩
    let σ : List ℕ → ℕ := fun l ↦ s l.length
    have h : ∀ n < G.moves, play σ τ n = s n :=
      G.play_agrees_before (fun n _ _ ↦ by simp [σ, length_history]) hs
    exact hτ _ (followsII_play σ τ) ((G.mem_payoff_iff_of_agree h).2 hmem)

/-- Exactly one player has a winning strategy in the finite-length game. -/
theorem exactly_one_wins (G : FiniteComputableGame) :
    (G.FirstWins ∨ G.SecondWins) ∧ ¬ (G.FirstWins ∧ G.SecondWins) := by
  rw [G.firstWins_iff_iWins, G.secondWins_iff_iiWins]
  exact ⟨determined_of_isOpen G.isOpen_payoff, not_iWins_and_iiWins G.payoff⟩

end FiniteComputableGame

end MathlibExt.GameTheory
