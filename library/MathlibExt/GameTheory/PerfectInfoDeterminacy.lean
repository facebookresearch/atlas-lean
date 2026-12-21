/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZermeloDeterminacy

/-!
# Subgame perfection and winners in finite perfect-information trees

A subgame-perfect profile is in particular a Nash equilibrium of its tree, and each of its
restrictions to a child subtree is subgame perfect. The converse of the first statement fails:
a Nash equilibrium can rest on a choice off the path of play that is not optimal in its own
subtree.

In an alternating two-person win-lose tree, Zermelo determinacy gives a player with a winning
strategy. Here we derive that the two players cannot both have one, so exactly one player
can force a win. A winning strategy need not be unique.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994,
  Definition 97.2 (subgame perfect equilibrium) and Proposition 99.2.
* Anna R. Karlin and Yuval Peres, *Game Theory, Alive*, American Mathematical Society, 2017,
  Theorem 1.2.2 (p. 21).
-/

@[expose] public section

namespace MathlibExt.GameTheory.PerfectInfoGame

namespace Profile

/-- A subgame-perfect profile is a Nash equilibrium of its tree. -/
theorem IsSubgamePerfect.isNash {ι : Type*} {t : PerfectInfoGame ι} {τ : Profile t}
    (h : τ.IsSubgamePerfect) : τ.IsNash := by
  cases h with
  | leaf payoff =>
    intro j τ' hdev
    cases hdev
    exact le_rfl
  | node hnash _ => exact hnash

/-- Each restriction of a subgame-perfect profile to a child subtree is subgame perfect. -/
theorem IsSubgamePerfect.sub {ι : Type*} {i : ι} {n : ℕ} {child : Fin (n + 1) → PerfectInfoGame ι}
    {a : Fin (n + 1)} {sub : ∀ k, Profile (child k)}
    (h : (Profile.node i child a sub).IsSubgamePerfect) (k : Fin (n + 1)) :
    (sub k).IsSubgamePerfect := by
  cases h with
  | node _ hsub => exact hsub k

end Profile

/-- `s` is a winning strategy of player `i`: every profile in which `i` plays `s` pays `i`
the amount `1` in the induced normal form. -/
def IsWinningStrategy (t : PerfectInfoGame (Fin 2)) (i : Fin 2) (s : Strategy.{0, 0} t i) :
    Prop :=
  ∀ σ : ∀ j, Strategy t j, σ i = s → (inducedGame.{0, 0} t).payoff i σ = 1

private theorem outcome_winLose {t : PerfectInfoGame (Fin 2)} (τ : Profile t)
    {previous : Option (Fin 2)} (h : IsAlternatingWinLose previous t) :
    ∃ winner : Fin 2, ∀ k, τ.outcome k = if k = winner then 1 else 0 := by
  induction τ generalizing previous with
  | leaf payoff =>
    cases h with
    | leaf winner hpayoff => exact ⟨winner, hpayoff⟩
  | node mover child a sub ih =>
    cases h with
    | node _ hchild => exact ih a (hchild a)

/-- **Opposing winners are impossible.** In an alternating win-lose tree, if player `i` and
player `j` both have winning strategies, then `i = j`. -/
theorem eq_of_isWinningStrategy {t : PerfectInfoGame (Fin 2)}
    (h : IsAlternatingWinLose none t) {i j : Fin 2} {s : Strategy t i} {s' : Strategy t j}
    (hs : IsWinningStrategy t i s) (hs' : IsWinningStrategy t j s') : i = j := by
  by_contra hij
  let ρ : ∀ k, Strategy t k := fun k => (strategy_nonempty t k).some
  let σ : ∀ k, Strategy t k := Function.update (Function.update ρ i s) j s'
  have hσi : σ i = s := by
    simp only [σ, Function.update_of_ne hij, Function.update_self]
  have hσj : σ j = s' := by
    simp only [σ, Function.update_self]
  have h1 : (assemble σ).outcome i = 1 := hs σ hσi
  have h2 : (assemble σ).outcome j = 1 := hs' σ hσj
  obtain ⟨w, hw⟩ := outcome_winLose (assemble σ) h
  rw [hw] at h1 h2
  have hiw : i = w := by
    by_contra hne
    simp [hne] at h1
  have hjw : j = w := by
    by_contra hne
    simp [hne] at h2
  exact hij (hiw.trans hjw.symm)

/-- In a finite alternating two-player win-lose tree, if one player can force a win,
the other player has no winning strategy. -/
theorem not_isWinningStrategy_of_ne {t : PerfectInfoGame (Fin 2)}
    (h : IsAlternatingWinLose none t) {i j : Fin 2} (hij : i ≠ j) {s : Strategy t i}
    (hs : IsWinningStrategy t i s) (s' : Strategy t j) : ¬ IsWinningStrategy t j s' :=
  fun hs' => hij (eq_of_isWinningStrategy h hs hs')

/-- **Exactly one player can force a win** in a finite alternating two-person win-lose tree. -/
theorem existsUnique_isWinningStrategy (t : PerfectInfoGame (Fin 2))
    (h : IsAlternatingWinLose none t) : ∃! i : Fin 2, ∃ s, IsWinningStrategy t i s := by
  obtain ⟨i, s, hs⟩ := exists_winning_strategy t h
  exact ⟨i, ⟨s, hs⟩, fun j ⟨_, hs'⟩ => (eq_of_isWinningStrategy h hs hs').symm⟩

end MathlibExt.GameTheory.PerfectInfoGame
