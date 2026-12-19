/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LocalConnectionDiameter
import Mathlib.Tactic.NormNum

/-!
# Tests for the social cost of a diameter-d equilibrium

On two vertices, `false` buys the link to `true` and `true` buys nothing. At every edge price
this profile is a pure Nash equilibrium: without its link `false` would be disconnected, and
`true` gains nothing by buying the link a second time. Its graph is the single link, of diameter
`1`, so its social cost is at most `3` times that of every profile. At price `2` it costs `4`.
-/

open MathlibExt.GameTheory.LocalConnection Finset SimpleGraph
open scoped NNReal ENNReal

namespace MathlibExtTest.GameTheory.LocalConnectionDiameter

def other (u : Bool) : {v : Bool // v ≠ u} :=
  ⟨!u, by cases u <;> decide⟩

/-- `false` buys the link to `true`; `true` buys nothing. -/
def oneBuyer : Profile Bool
  | false => {other false}
  | true => ∅

theorem boolUniv : (univ : Finset Bool) = {false, true} := by
  ext u
  cases u <;> simp

theorem oneBuyer_network : network oneBuyer = ⊤ := by
  ext u v
  cases u <;> cases v <;> simp [network_adj_iff, buys, oneBuyer, other]

theorem distanceCost_top (u : Bool) : distanceCost (⊤ : SimpleGraph Bool) u = 1 := by
  cases u <;> norm_num [distanceCost, edist_top, boolUniv]

theorem strategy_eq (u : Bool) (t : Strategy Bool u) : t = ∅ ∨ t = {other u} := by
  rcases t.eq_empty_or_nonempty with h | ⟨w, hw⟩
  · exact Or.inl h
  · right
    have hw' : w = other u := by
      apply Subtype.ext
      have := w.2
      cases u <;> cases hb : w.1 <;> simp_all [other]
    ext x
    have hx : x = other u := by
      apply Subtype.ext
      have := x.2
      cases u <;> cases hb : x.1 <;> simp_all [other]
    simp [hx, ← hw', hw]

theorem oneBuyer_isNashEquilibrium (α : ℝ≥0) : IsNashEquilibrium α oneBuyer := by
  intro u t
  rcases strategy_eq u t with rfl | rfl
  · cases u
    · -- `false` gives up its link: the graph has no link and `false` pays `∞`
      have hnet : network (Function.update oneBuyer false ∅) = ⊥ := by
        ext x y
        cases x <;> cases y <;>
          simp [network_adj_iff, buys, Function.update, oneBuyer]
      rw [playerCost, playerCost, hnet]
      have : distanceCost (⊥ : SimpleGraph Bool) false = ⊤ := by
        simp [distanceCost, edist_bot]
      rw [this]
      simp
    · -- `true` keeps buying nothing
      have : Function.update oneBuyer true ∅ = oneBuyer := by
        funext x
        cases x <;> simp [Function.update, oneBuyer]
      rw [this]
  · cases u
    · -- `false` keeps its link
      have : Function.update oneBuyer false {other false} = oneBuyer := by
        funext x
        cases x <;> simp [Function.update, oneBuyer]
      rw [this]
    · -- `true` buys the link a second time: its distance cost stays at least `1`
      rw [playerCost, playerCost, oneBuyer_network, distanceCost_top]
      have h1 : (1 : ℝ≥0∞) ≤ distanceCost (network (Function.update oneBuyer true {other true}))
          true := by
        have : (1 : ℕ∞) ≤ (network (Function.update oneBuyer true {other true})).edist true false :=
          Order.one_le_iff_pos.mpr (edist_pos_of_ne (by decide))
        calc (1 : ℝ≥0∞) ≤ ((network (Function.update oneBuyer true {other true})).edist true false :
              ℝ≥0∞) := by simpa using ENat.toENNReal_le.mpr this
          _ ≤ distanceCost (network (Function.update oneBuyer true {other true})) true :=
              Finset.single_le_sum (f := fun v =>
                ((network (Function.update oneBuyer true {other true})).edist true v : ℝ≥0∞))
                (fun _ _ => bot_le) (mem_univ false)
      simp only [oneBuyer, card_empty, Nat.cast_zero, mul_zero, zero_add]
      exact h1.trans le_add_self

theorem oneBuyer_ediam_le : (network oneBuyer).ediam ≤ (1 : ℕ) := by
  rw [oneBuyer_network, ediam_le_iff]
  intro x y
  rw [edist_top]
  split_ifs <;> simp

example (α : ℝ≥0) (s' : Profile Bool) :
    socialCost α oneBuyer ≤ 3 * (1 : ℕ) * socialCost α s' :=
  socialCost_le_three_mul_of_isNashEquilibrium (oneBuyer_isNashEquilibrium α) oneBuyer_ediam_le s'

example : socialCost 2 oneBuyer = 4 := by
  rw [socialCost_eq, oneBuyer_network]
  norm_num [purchaseCount, oneBuyer, boolUniv, totalDistance, distanceCost, edist_top]

end MathlibExtTest.GameTheory.LocalConnectionDiameter
