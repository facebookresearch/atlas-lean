/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Coordinates
import Mathlib.Tactic.Linarith

/-!
# Size and cost of a round

For `k²` repetitions of the table with `k > 0`, the logarithmic lower bounds
for the deck size and the product of the dimensions have error terms linear
in `k`. The size upper bounds determine the number of translations for the final cover.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal.Network

open Finset

noncomputable section

variable (D : Network)

private theorem inactive_nil {r : Row} (h : r.Terminal) : r.cards = [] :=
  List.isEmpty_iff.mp h.spec.1

/-- The active rows have total entropy `totalEntropy` and each of their three cost sums is at
most `costCeiling`. -/
theorem sums : (∑ g, (D.row g).entropy) = totalEntropy ∧
    (∑ g, (D.row g).totalX) ≤ (costCeiling : ℤ) ∧
    ∀ b, (∑ g, (D.row g).totalSide b) ≤ (costCeiling : ℤ) := by
  rw [D.sum_active Row.entropy (fun _ h => by simp [Row.entropy, inactive_nil h]),
    D.sum_active Row.totalX (fun _ h => by simp [Row.totalX, inactive_nil h])]
  refine ⟨D.good.entropy, D.good.x, fun b => ?_⟩
  rw [D.sum_active (fun r => r.totalSide b) (fun _ h => by simp [Row.totalSide, inactive_nil h])]
  cases b
  · exact D.good.y
  · exact D.good.z

private theorem leaf_sum : (∑ i, (D.leaf i).volume) = totalVolume := by
  have empty (r : Row) (h : r.Admissible) : r.volume = 0 := by
    have e := h.shape
    simp only [Row.checkShape, h.active, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      and_assoc] at e
    obtain ⟨_, _, _, _, _, _, he, _⟩ := e
    simp [Row.volume, ids, List.isEmpty_iff.mp he]
  exact (D.sum_leaf _ empty).trans D.good.vol

/-- The deck count is positive for every repetition count. -/
theorem deck_pos (n : ℕ) : 0 < Fintype.card (D.Deck n) :=
  Fintype.card_pos_iff.mpr ⟨fun _ => idDeal _ _⟩

/-- Sum the error coefficients for active card multiplicities. -/
def deckError := ∑ g, errorBudget (D.row g).copies

/-- Sum the error coefficients for leaf frequencies. -/
def dimError := ∑ i, errorBudget (D.leaf i).freq

/-- For `k > 0`, the log deck count at `k²` is at least
`k² * totalEntropy / unitCost - deckError * k`. -/
theorem deck_lower {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ 2 * totalEntropy / unitCost ≤
      Real.log (Fintype.card (D.Deck (k ^ 2))) + D.deckError * k := by
  have m := sum_le_sum (s := univ) fun i _ => (D.active i).deal_lower hk
  rw [← sum_div, ← mul_sum, ← Nat.cast_sum, D.sums.1, sum_add_distrib, ← sum_mul] at m
  have hp (i : D.Active) : 0 < Fintype.card ((D.row i).Hand (k ^ 2)) :=
    Fintype.card_pos_iff.mpr ⟨idDeal _ _⟩
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (by
    intro i _; exact Nat.cast_ne_zero.mpr (hp i).ne')]
  exact m

private theorem dim_card (n : ℕ) : D.A n * D.B n * D.C n =
    ∏ i : D.Leaf, Fintype.card ((D.leaf i).Packet n) := by
  let f (i : D.Leaf) := Fintype.card ((D.leaf i).Packet n)
  have part (s : Axis) : Fintype.card (D.Dimension n s) =
      ∏ i : D.Leaf, if D.owner i = s then f i else 1 := by
    rw [Fintype.card_pi, ← prod_filter]
    exact (prod_subtype (p := fun i => D.owner i = s) _ (by simp) f).symm
  rw [A, B, C, part, part, part, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by cases e : D.owner i <;> simp [f]

/-- For `k > 0`, the log product of dimensions at `k²` is at least
`k² * totalVolume / unitCost - dimError * k`. -/
theorem dim_lower {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ 2 * totalVolume / unitCost ≤
      Real.log (D.A (k ^ 2) * D.B (k ^ 2) * D.C (k ^ 2) : ℕ) + D.dimError * k := by
  have m := sum_le_sum (s := univ) fun i _ => ((D.terminal i).packet_lower hk).2
  rw [← sum_div, ← mul_sum, ← Nat.cast_sum, D.leaf_sum, sum_add_distrib, ← sum_mul] at m
  rw [D.dim_card, Nat.cast_prod, Real.log_prod (by
    intro i _; exact Nat.cast_ne_zero.mpr (D.packet_pos _ i).ne')]
  exact m

private theorem deal_upper {r : Row} (h : r.Admissible) (n : ℕ) :
    Fintype.card (r.Hand n) ≤ (r.cards.length ^ r.source.count) ^ n := by
  have e : Fintype.card (r.Slots n) = r.source.count * n := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin, ← sum_mul, h.mass]
  have f : Function.Injective (Subtype.val : r.Hand n → (r.Slots n → r.Atom)) :=
    Subtype.val_injective
  simpa only [Fintype.card_fun, Fintype.card_fin, e, ← pow_mul] using
    Fintype.card_le_of_injective _ f

private theorem packet_upper {r : Row} (h : r.Terminal) (n : ℕ) :
    Fintype.card (r.Packet n) ≤ (2401 ^ r.source.count) ^ n := by
  let encode (a : r.Packet n) (i : Positions r.freq n) := (a.2 i).val
  have f : Function.Injective encode := fun _ _ e => Row.packet_ext (congrFun e)
  have e : Fintype.card (Positions r.freq n) = r.source.count * n := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin, ← sum_mul, h.mass]
  have d := Fintype.card_le_of_injective _ f
  rw [Fintype.card_fun, e, show Fintype.card Block = 2401 by decide +kernel, pow_mul] at d
  exact d

/-- Multiply the active card counts and the leaf alphabet bound 2401, each raised to the
corresponding source count. -/
def shell := (∏ g, (D.row g).cards.length ^ (D.row g).source.count) *
    (∏ i, 2401 ^ (D.leaf i).source.count)

/-- At `n` repetitions the deck count times the product of dimensions is at most `shell^n`. -/
theorem size_limit (n : ℕ) : Fintype.card (D.Deck n) * (D.A n * D.B n * D.C n) ≤ D.shell ^ n := by
  rw [D.dim_card, Fintype.card_pi, shell, mul_pow, ← prod_pow, ← prod_pow]
  exact Nat.mul_le_mul (prod_le_prod fun i _ => deal_upper (D.active i) n)
    (prod_le_prod fun i _ => packet_upper (D.terminal i) n)

/-- At `n` repetitions the first row has `freeSlots * n` slots. -/
theorem fresh_count (n : ℕ) : Fintype.card (D.start.Slots n) = freeSlots * n := by
  have hs : (∑ i, D.start.copies i) = freeSlots := by
    have e : (∑ i, D.start.copies i) = D.start.source.count := (D.active none).mass
    rw [D.initial] at e; exact e
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin, ← sum_mul, hs]

/-- Sum the source counts of the internal rows after the first. -/
def initialCost := ∑ i : D.InternalRow, (D.source i.val).count

/-- A raw stock position consists of an internal row and a position on its repeated source tape. -/
abbrev RawStock (n : ℕ) := Σ i : D.InternalRow, Fin ((D.source i.val).count * n)

/-- At `n` repetitions there are `initialCost * n` raw stock positions. -/
theorem raw_count (n : ℕ) : Fintype.card (D.RawStock n) = D.initialCost * n := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin, ← sum_mul, initialCost]

end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal.Network
