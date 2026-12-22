/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EuclidGameCalkinWilf
import MathlibExt.GameTheory.EuclidGameContinuedFraction
import MathlibExt.GameTheory.EuclidGameGoldenRemoteness

/-!
# Counting positions of maximal remoteness in Euclid

For positive entries with the first at least the second, the left child increases remoteness by one.
The right child increases it by one only for even remoteness, leaving it unchanged otherwise.
Swapping entries exchanges the roles of the two children. Since remoteness is bounded by the
row index, the count therefore doubles after even rows and stays constant after odd rows.
-/

namespace MetaMathlibExt

namespace count_max_remoteness_calkinWilfRow

-- Increasing the leading partial quotient by one rounds the remoteness up to an odd number.
private theorem remoteness_add_of_le {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    euclidRemoteness (a + b, b) =
      if Even (euclidRemoteness (a, b)) then euclidRemoteness (a, b) + 1
      else euclidRemoteness (a, b) := by
  rcases hba.eq_or_lt with rfl | hlt
  · have h₀ : euclidRemoteness (b, b) = 0 := by
      simp [euclid_smithRemoteness_of_nearby_piles hb hb (by omega) (by omega)]
    have h₁ := euclidRemoteness_mul_add hb le_rfl (le_refl 1)
    simpa [h₀] using h₁
  -- Divide a - 1 rather than a so the remainder d is in [1, b], even when b divides a.
  have hex : ∃ c d, 1 ≤ c ∧ 0 < d ∧ d ≤ b ∧ a = c * b + d := by
    refine ⟨(a - 1) / b, (a - 1) % b + 1, (Nat.one_le_div_iff hb).2 (by omega),
      Nat.succ_pos _, Nat.mod_lt _ hb, ?_⟩
    have := Nat.div_add_mod' (a - 1) b
    omega
  obtain ⟨c, d, hc, hd, hdb, rfl⟩ := hex
  rw [show c * b + d + b = (c + 1) * b + d by rw [Nat.succ_mul]; omega,
    euclidRemoteness_mul_add hd hdb (Nat.le_succ_of_le hc), euclidRemoteness_mul_add hd hdb hc]
  simp only [Nat.even_iff]
  split_ifs <;> omega

private theorem count_children_of_le {a b k : ℕ} (hb : 0 < b) (hba : b ≤ a)
    (hr : euclidRemoteness (a, b) ≤ k) :
    (if euclidRemoteness (a + b, b) = k + 1 then 1 else 0) +
      (if euclidRemoteness (a, a + b) = k + 1 then 1 else 0) =
    (if euclidRemoteness (a, b) = k then 1 else 0) * (if Even k then 2 else 1) := by
  have hleft : euclidRemoteness (a, a + b) = euclidRemoteness (a, b) + 1 := by
    rw [euclidRemoteness_swap (a + b) a]
    simpa using euclidRemoteness_mul_add hb hba (le_refl 1)
  rw [hleft, remoteness_add_of_le hb hba]
  by_cases h : euclidRemoteness (a, b) = k
  · rw [h]
    split_ifs <;> omega
  · simp [h, show euclidRemoteness (a, b) ≠ k + 1 by omega, apply_ite (· = k + 1)]

private theorem count_step (k : ℕ) :
    ((calkinWilfRow (k + 1)).countP fun p => euclidRemoteness p = k + 1) =
      ((calkinWilfRow k).countP fun p => euclidRemoteness p = k) * (if Even k then 2 else 1) := by
  rw [calkinWilfRow]
  generalize he : calkinWilfRow k = l
  have hl : ∀ p ∈ l, p ∈ calkinWilfRow k := by rw [he]; exact fun _ h => h
  clear he
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    have hp := hl (a, b) (by simp)
    obtain ⟨ha, hb⟩ := calkinWilfRow_pos hp
    have hr : euclidRemoteness (a, b) ≤ k := euclidRemoteness_le_row hp
    rw [List.countP_cons, Nat.add_mul, List.flatMap_cons, List.countP_append,
      ih (fun q hq => hl q (by simp [hq])), Nat.add_comm, Nat.add_left_cancel_iff]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add, decide_eq_true_eq]
    rcases le_total b a with h | h
    · exact count_children_of_le hb h hr
    · rw [Nat.add_comm a b, euclidRemoteness_swap b (b + a), euclidRemoteness_swap (b + a) a,
        Nat.add_comm, euclidRemoteness_swap b a]
      rw [euclidRemoteness_swap b a] at hr
      exact count_children_of_le ha h hr

end count_max_remoteness_calkinWilfRow

open count_max_remoteness_calkinWilfRow in
/-- **Positions of a Calkin–Wilf row with maximal optimal play in Euclid.** For every $k \ge 0$,
the number of positions in row $k$ of the Calkin–Wilf tree whose Smith remoteness in the Euclid
game is $k$ equals $2^{k/2}$ if $k$ is even and $2^{(k+1)/2}$ if $k$ is odd.

Smith remoteness is the length of optimal play when the winner hurries and the loser delays.

Source: Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions
of the Game Euclid*, The Fibonacci Quarterly 62.1 (2024), Proposition 6.1. -/
public theorem count_max_remoteness_calkinWilfRow (k : ℕ) :
    ((calkinWilfRow k).filter fun p =>
        SpragueGrundy.smithRemoteness euclidGame (show euclidGame.Pos from p) = k).length =
      if Even k then 2 ^ (k / 2) else 2 ^ ((k + 1) / 2) := by
  change ((calkinWilfRow k).filter fun p => euclidRemoteness p = k).length = _
  rw [← List.countP_eq_length_filter]
  induction k with
  | zero =>
    have h : euclidRemoteness (1, 1) = 0 :=
      Nat.eq_zero_of_le_zero (euclidRemoteness_le_row (k := 0) (p := (1, 1)) (by decide))
    simp [calkinWilfRow, h]
  | succ k ih =>
    rw [count_step, ih]
    by_cases he : Even k
    · simp only [Nat.even_add_one, he, not_true_eq_false, ite_false, ite_true]
      rw [show (k + 1 + 1) / 2 = k / 2 + 1 by omega, pow_succ]
    · simp [Nat.even_add_one, he]

end MetaMathlibExt
