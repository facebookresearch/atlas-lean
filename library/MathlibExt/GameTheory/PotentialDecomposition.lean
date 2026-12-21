/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGame

/-!
# Exact potential games are sums of coordination and dummy games

A game with real costs has an exact potential precisely when each player's cost is the sum
of a common profile cost and a player-specific term invariant under that player's unilateral
updates. The result uses decidable equality of players but requires neither finiteness nor
nonemptiness of the player or strategy types.

## References

* Dov Monderer and Lloyd S. Shapley, *Potential Games*, Games and Economic Behavior 14
  (1996), 124–143, §2, equation (2.2) with all weights equal to one (pp. 127–128).
  The decomposition is a direct consequence of this defining identity, in cost form.
* Sung-Ha Hwang and Luc Rey-Bellet, *Strategic decompositions of normal form games:
  Zero-sum games and potential games*, Games and Economic Behavior 122 (2020), 370–390,
  Definition 2.3(i), equation (5) (p. 373), describes the sum of identical-interest and
  nonstrategic games in its integrable payoff setting.
-/

public section

namespace MathlibExt.GameTheory.PotentialGame

/-- **Coordination plus dummy decomposition.** For a player type `ι` with decidable
equality and arbitrary strategy types `S i`, real costs `cost i s` admit an exact potential
if and only if there is a common real profile cost `P` and real residual costs `d i` such
that `cost i s = P s + d i s` for every player `i` and profile `s`, and `d i` is unchanged
when only player `i`'s strategy is updated. There are no finiteness or nonemptiness
assumptions. See Monderer and Shapley, *Potential Games* (1996), §2, equation (2.2)
with all weights equal to one, for the defining identity. -/
theorem exists_exactPotential_iff_coordination_add_dummy {ι : Type*} [DecidableEq ι]
    {S : ι → Type*} (cost : ι → (∀ j, S j) → ℝ) :
    (∃ Φ, IsExactPotential cost Φ) ↔
      ∃ (P : (∀ j, S j) → ℝ) (d : ι → (∀ j, S j) → ℝ),
        (∀ i s, cost i s = P s + d i s) ∧
          (∀ s i (a : S i), d i (Function.update s i a) = d i s) := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Φ, fun i s => cost i s - Φ s, ?_, ?_⟩
    · intro i s
      rw [add_comm, sub_add_cancel]
    · intro s i a
      have h := hΦ s i a
      linarith only [h]
  · rintro ⟨P, d, hcost, hd⟩
    refine ⟨P, ?_⟩
    intro s i a
    rw [hcost i (Function.update s i a), hcost i s, hd s i a, add_sub_add_right_eq_sub]

end MathlibExt.GameTheory.PotentialGame
