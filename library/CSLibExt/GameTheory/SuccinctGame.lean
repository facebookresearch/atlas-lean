/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.SemialgebraicInstance
public import MathlibExt.GameTheory.StrategicGame

/-! # Succinct representations of finite strategic games -/

@[expose] public section

open MetaMathlibExt.ComplexityTheory

namespace MathlibExt.GameTheory

/-- A succinct game describes a family of finite games by a bitstring language `I`, a type
function `T` and an integer utility function `U`. At each accepted word `z`, `T z` gives
the player count `n ≥ 2` and the strategy counts `t i ≥ 2`. Player `i : Fin n` and strategy
`j : Fin (t i)` have external labels `i + 1` and `j + 1`. The induced `StrategicGame` uses
these finite types and embeds the integer utilities into the reals.

The input decision problem belongs to `P`. One polynomial-time map computes the type on
accepted inputs, and another computes the utility on all legal queries. Both use the canonical
bitstring encodings: counts and labels are binary naturals, tuples are lists in player order,
and utilities are signed integers. The maps have no prescribed answers outside those domains.
No polynomial bound on the strategy counts themselves is imposed.

The choice of `P` for recognition and `IsPolyTime` with these encodings makes the efficiency
requirements precise here; the source does not specify these encodings.

Source: [C. H. Papadimitriou and T. Roughgarden, *Computing Correlated Equilibria in
Multi-Player Games* (§2, pp. 6–7 of the authors' manuscript, after
Example 2.2)][papadimitriou2008ce]. -/
structure SuccinctGame where
  /-- The input set is the true fiber of this decision problem. -/
  I : DecisionProblem
  /-- Recognizing valid descriptions takes polynomial time. -/
  inP : I ∈ P
  /-- Player count and the corresponding tuple of strategy counts. -/
  T : {z // I z = true} → Σ n : ℕ, Fin n → ℕ
  /-- There are at least two players. -/
  players : ∀ z, 2 ≤ (T z).1
  /-- Each player has at least two choices. -/
  strategies : ∀ z i, 2 ≤ (T z).2 i
  /-- Signed payoff for one player at a pure profile of the given input. -/
  U : ∀ z, Fin (T z).1 → ((i : Fin (T z).1) → Fin ((T z).2 i)) → ℤ
  /-- A single type algorithm works across all input lengths. -/
  typePoly : ∃ A : List Bool → ℕ × List ℕ, IsPolyTime A ∧
    ∀ z, A z.val = ((T z).1, List.ofFn (T z).2)
  /-- A single utility algorithm works across all games, players and profiles. -/
  utilityPoly : ∃ A : List Bool × ℕ × List ℕ → ℤ, IsPolyTime A ∧
    ∀ z p s, A (z.val, p.val + 1, List.ofFn fun i ↦ (s i).val + 1) = U z p s
  /-- The induced game, with payoffs fixed by `U`; the default constructs it from the data. -/
  game : ∀ z, {G : StrategicGame (Fin (T z).1) (fun i ↦ Fin ((T z).2 i)) //
      ∀ p s, G.payoff p s = (U z p s : ℝ)} := fun z ↦
    ⟨{ payoff := fun p s ↦ (U z p s : ℝ)
       strategy_nonempty := fun i ↦ ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 2) (strategies z i)⟩⟩ },
      fun _ _ ↦ rfl⟩

end MathlibExt.GameTheory
