/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.NormalForm
public import MathlibExt.GameTheory.PotentialGame
public import MathlibExt.GameTheory.PotentialGamesImprovement

@[expose] public section

/-! # Exact potential games as strategic-form games

Exact potential games are stated twice. `MathlibExt.GameTheory.PotentialGames` declares
`IsExactPotential` and `IsPureNash` in the root namespace, for finitely many players with finite
nonempty strategy sets, and `MathlibExt.GameTheory.PotentialGamesImprovement` builds improvement
paths on them. `MathlibExt.GameTheory.PotentialGame` declares the same conditions in its own
namespace without finiteness and proves Rosenthal's theorem with them. The strategic-form game
`StrategicGame` has payoffs, and its cost view `StrategicGame.cost` is minus the payoff
(`MathlibExt.GameTheory.NormalForm`).

Under the finiteness assumptions the two vocabularies agree. In a strategic-form game with
finitely many players and finite nonempty strategy sets, an exact potential `Φ` of the costs is,
read for payoffs, the exact potential `-Φ` in the orientation of Monderer and Shapley; Nash
equilibria are the pure Nash equilibria of the costs, a game with finitely many profiles and an
exact potential has a Nash equilibrium, and the last profile of a finite strict improvement path
that cannot be extended is a pure Nash equilibrium (an endpoint statement; it does not say play
reaches such a path, and improvement cycles can run forever in general). For congestion games,
Rosenthal's potential gives the finite improvement property: there is no infinite sequence of
strictly improving moves, so improvement paths terminate, and the same endpoint statement
applies to their last profiles.

## Main results

* `PotentialGame.isExactPotential_iff_root`, `PotentialGame.isPureNash_iff_root`: the two
  vocabularies agree.
* `PotentialGame.isExactPotential_cost_iff`: exact potentials of the cost view in payoff terms.
* `PotentialGame.isPureNash_cost_iff_isNash`, `PotentialGame.isPureNash_iff_isNash_ofCost`:
  Nash equilibria of strategic-form games and of games given by costs.
* `PotentialGame.IsExactPotential.exists_isNash`: Monderer–Shapley, Corollary 2.2.
* `StrategicGame.isNash_of_isMaximalImprovementPath`: the last profile of a finite strict
  improvement path that cannot be extended is a Nash equilibrium.
* `PotentialGame.CongestionGame.isExactPotential_potential_root`,
  `PotentialGame.CongestionGame.wellFounded_improvingMove`: Rosenthal's theorem in the root
  vocabulary and the finite improvement property (termination). Combined with the general
  endpoint theorem `maximal_improvement_path_ends_at_nash`, maximal improvement paths in a
  congestion game end at pure Nash equilibria.

## References

* D. Monderer and L. S. Shapley, "Potential games", Games Econom. Behav. 14 (1996), 124–143,
  Lemma 2.1, Corollary 2.2 and Lemma 2.3.
* R. W. Rosenthal, "A class of games possessing pure-strategy Nash equilibria",
  Int. J. Game Theory 2 (1973), 65–67, Theorem 1.
-/

namespace MathlibExt.GameTheory

namespace PotentialGame

section Root

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  [∀ i, Nonempty (S i)]

/-- With finitely many players and finite nonempty strategy sets, `IsExactPotential` is the
root `IsExactPotential` of `MathlibExt.GameTheory.PotentialGames`. -/
theorem isExactPotential_iff_root {c : ι → (∀ i, S i) → ℝ} {Φ : (∀ i, S i) → ℝ} :
    IsExactPotential c Φ ↔ _root_.IsExactPotential c Φ := by
  constructor
  · intro h i s a
    exact h s i a
  · intro h s i a
    exact h i s a

/-- With finitely many players and finite nonempty strategy sets, `IsPureNash` is the root
`IsPureNash` of `MathlibExt.GameTheory.PotentialGames`. -/
theorem isPureNash_iff_root {c : ι → (∀ i, S i) → ℝ} {s : ∀ i, S i} :
    IsPureNash c s ↔ _root_.IsPureNash c s := by
  constructor
  · intro h i a
    exact h i a
  · intro h i a
    exact h i a

end Root

section Strategic

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*}

/-- `Φ` is an exact potential of the costs of `G` when every unilateral deviation changes the
deviator's payoff by the change in `-Φ`: for payoffs, `-Φ` is an exact potential in the sense
of Monderer and Shapley (1996, §2). -/
theorem isExactPotential_cost_iff (G : StrategicGame ι S) (Φ : (∀ i, S i) → ℝ) :
    IsExactPotential G.cost Φ ↔
      ∀ σ i (t : S i), G.payoff i (Function.update σ i t) - G.payoff i σ =
        Φ σ - Φ (Function.update σ i t) := by
  constructor
  · intro h σ i t
    have hEq := h σ i t
    simp only [StrategicGame.cost_eq] at hEq
    linarith
  · intro h σ i t
    have hEq := h σ i t
    simp only [StrategicGame.cost_eq]
    linarith

/-- The Nash equilibria of a strategic-form game are the pure Nash equilibria of its costs. -/
theorem isPureNash_cost_iff_isNash (G : StrategicGame ι S) (σ : ∀ i, S i) :
    IsPureNash G.cost σ ↔ G.IsNash σ := by
  rw [StrategicGame.isNash_iff_update_le G σ]
  constructor
  · intro h i a
    have hle := h i a
    simp only [StrategicGame.cost_eq] at hle
    exact neg_le_neg_iff.mp hle
  · intro h i a
    have hle := h i a
    simp only [StrategicGame.cost_eq]
    exact neg_le_neg_iff.mpr hle

/-- The pure Nash equilibria of the game with costs `c` are the Nash equilibria of the
strategic-form game `StrategicGame.ofCost c h`. -/
theorem isPureNash_iff_isNash_ofCost (c : ι → (∀ i, S i) → ℝ) (h : ∀ i, Nonempty (S i))
    (σ : ∀ i, S i) : IsPureNash c σ ↔ (StrategicGame.ofCost c h).IsNash σ := by
  have hiff := isPureNash_cost_iff_isNash (StrategicGame.ofCost c h) σ
  rw [StrategicGame.cost_ofCost] at hiff
  exact hiff

/-- A strategic-form game with finitely many strategy profiles and an exact potential of its
costs has a Nash equilibrium (Monderer–Shapley 1996, Corollary 2.2). -/
theorem IsExactPotential.exists_isNash [Finite (∀ i, S i)] {G : StrategicGame ι S}
    {Φ : (∀ i, S i) → ℝ} (hΦ : IsExactPotential G.cost Φ) : ∃ σ, G.IsNash σ := by
  have hne : Nonempty (∀ i, S i) := ⟨fun i => Classical.choice (G.strategy_nonempty i)⟩
  obtain ⟨σ, hσ⟩ := @IsExactPotential.exists_isPureNash _ _ _ _ _ _ hne hΦ
  exact ⟨σ, (isPureNash_cost_iff_isNash G σ).mp hσ⟩

end Strategic

namespace CongestionGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} {R : Type*} [DecidableEq R]
  (G : CongestionGame ι R S)

/-- **Rosenthal's theorem** (Rosenthal 1973, Theorem 1) in the root vocabulary of
`MathlibExt.GameTheory.PotentialGames`. -/
theorem isExactPotential_potential_root [Fintype R] [∀ i, Fintype (S i)]
    [∀ i, Nonempty (S i)] : _root_.IsExactPotential G.cost G.potential := by
  exact isExactPotential_iff_root.mp G.isExactPotential_potential

/-- **Finite improvement property** of congestion games (Rosenthal 1973; Monderer–Shapley
1996, Lemma 2.3), for finitely many resources and strategies: there is no infinite sequence
of strictly improving unilateral moves. -/
theorem wellFounded_improvingMove [Finite R] [∀ i, Finite (S i)] :
    WellFounded (ImprovingMove G.cost) := by
  cases nonempty_fintype R
  exact G.isExactPotential_potential.wellFounded_improvingMove

end CongestionGame

end PotentialGame

namespace StrategicGame

/-- In a game with finitely many players and finite nonempty strategy sets, the last profile
of a finite strict improvement path of the costs of `G` that cannot be extended is a Nash
equilibrium of `G` (`maximal_improvement_path_ends_at_nash` for the strategic-form game). -/
theorem isNash_of_isMaximalImprovementPath {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] (G : StrategicGame ι S) {path : List (∀ i, S i)}
    {σ : ∀ i, S i} (hmax : @IsMaximalImprovementPath ι _ _ S _ G.strategy_nonempty G.cost path)
    (hlast : path.getLast? = some σ) : G.IsNash σ := by
  rw [isNash_iff_isPureNash_cost G σ]
  exact @_root_.maximal_improvement_path_ends_at_nash _ _ _ _ _ G.strategy_nonempty _ _ _
    hmax hlast

end StrategicGame

end MathlibExt.GameTheory
