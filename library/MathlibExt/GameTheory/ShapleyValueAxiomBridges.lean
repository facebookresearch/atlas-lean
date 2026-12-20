/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueAxioms

@[expose] public section

/-! # Interchangeable players as swap invariance, and the Shapley value from dividends

Osborne and Rubinstein call two players interchangeable when they make the same marginal
contribution to every coalition containing neither (`AreInterchangeable`). This is exactly
invariance of the game under the transposition of the two players: `AreInterchangeable` gives
the invariance (`AreInterchangeable.charFun_swap_image`) and the invariance gives back
`AreInterchangeable`. The permutation form is the hypothesis of `IsSymmetric`.

Writing a game in the basis of unanimity games, `v = ∑_{T ≠ ∅} α_T(v) u_T` with the Möbius
coefficients (Harsanyi dividends) `α_T(v) = mobiusCoeff v T`, Shapley's formula pays each player
`i` the sum of `α_T(v) / |T|` over the coalitions `T` containing `i`: every dividend is shared
equally among the members of its coalition.

## Main results

* `areInterchangeable_iff_charFun_swap_image`: players are interchangeable exactly when
  swapping them preserves the worth of every coalition.
* `shapleyFormula_eq_sum_mobiusCoeff_div`: `φ_i(v) = ∑_{T ∋ i} α_T(v) / |T|`.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press (1994), §14.4.2,
  definition of interchangeable players (p. 292) and the proof of Proposition 293.1
  (pp. 293–294), where the value of a combination of unanimity games is computed from the
  shares of each term.
* L. S. Shapley, "A value for n-person games", Contributions to the Theory of Games II, Ann. of
  Math. Stud. 28, Princeton Univ. Press (1953), 307–317.
-/

namespace MathlibExt.GameTheory.ShapleyValue

open Finset

variable {Player : Type*} [DecidableEq Player]

/-- **Swap invariance makes players interchangeable.** If exchanging `i` and `j` maps every
coalition to one of the same worth, then `i` and `j` make the same marginal contribution to
every coalition containing neither. -/
theorem areInterchangeable_of_charFun_swap_image {v : CoopGame Player} {i j : Player}
    (h : ∀ S : Set Player, v.charFun (Equiv.swap i j '' S) = v.charFun S) :
    AreInterchangeable v i j := by
  intro S hi hj
  have hfix : Equiv.swap i j '' S = S := by
    conv_rhs => rw [← Set.image_id S]
    refine Set.image_congr fun x hx => ?_
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ hx)) (fun h => hj (h ▸ hx))
  have himage : Equiv.swap i j '' insert i S = insert j S := by
    rw [Set.image_insert_eq, Equiv.swap_apply_left, hfix]
  have := h (insert i S)
  rw [himage] at this
  rw [this]

/-- **Interchangeable players are the players a transposition leaves the game fixed for**
(Osborne and Rubinstein 1994, p. 292). Players `i` and `j` are interchangeable in `v` exactly
when `v(τ(S)) = v(S)` for every coalition `S`, where `τ` exchanges `i` and `j`. -/
theorem areInterchangeable_iff_charFun_swap_image {v : CoopGame Player} {i j : Player} :
    AreInterchangeable v i j ↔ ∀ S : Set Player, v.charFun (Equiv.swap i j '' S) = v.charFun S :=
  ⟨AreInterchangeable.charFun_swap_image, areInterchangeable_of_charFun_swap_image⟩

variable [Fintype Player]

/-- **The Shapley value shares each dividend equally among its coalition.** For every game `v`
on a finite set of players and every player `i`,
`φ_i(v) = ∑_{T ∋ i} α_T(v) / |T|`, where `α_T(v) = mobiusCoeff v T` is the coefficient of the
unanimity game `u_T` in `v` (`game_expansion`, `mobiusCoeff_unique`). The coefficients may be
negative; only nonempty coalitions contain `i`, so no division by zero occurs. -/
theorem shapleyFormula_eq_sum_mobiusCoeff_div (v : CoopGame Player) (i : Player) :
    shapleyFormula v i =
      ∑ T ∈ univ.powerset.filter (fun T => i ∈ T), mobiusCoeff v T / (T.card : ℝ) := by
  classical
  conv_lhs => rw [game_expansion v]
  rw [map_sum, Finset.sum_apply]
  have hterm : ∀ T ∈ univ.powerset.filter (fun T : Finset Player => T ≠ ∅),
      shapleyFormula (mobiusCoeff v T • unanimity T) i =
        if i ∈ T then mobiusCoeff v T / (T.card : ℝ) else 0 := by
    intro T hT
    rw [map_smul, Pi.smul_apply, smul_eq_mul,
      shapleyFormula_unanimity (nonempty_iff_ne_empty.mpr (mem_filter.mp hT).2)]
    split_ifs <;> simp [div_eq_mul_inv]
  rw [sum_congr rfl hterm, ← sum_filter, filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [mem_filter, mem_powerset, subset_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨ne_empty_of_mem h, h⟩⟩

end MathlibExt.GameTheory.ShapleyValue
