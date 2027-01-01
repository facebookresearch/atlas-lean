/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Largest exposure of one named outcome in a tie-free cyclic contest -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CyclicBoutExposure

/-- **Local recommendation constraints around six unequal matchups.** Index the three
hands clockwise as $0,1,2$, each beating its predecessor. Starting at $(0,2)$, list
$$(0,2),(1,2),(1,0),(2,0),(2,1),(0,1).$$
The coordinates are frequencies, not probabilities conditional on a recommendation.
Write $p=1/(1+d_1)$ and $q=1/(1+d_2)$ for the reciprocals of one plus each player's
positive tie penalty. The next frequency must be at least $q$ times the current one
when the second player's hand is fixed, and at least $p$ times it when the first
player's hand is fixed. Take those six recommendation constraints as given. A victory
pays one unit, a defeat zero; ties have no mass in the device.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, asks about costly ties
in a cyclic contest. The six labeled frequency constraints are defined here. -/
def legal (p q : ℝ) (x : Fin 6 → ℝ) := (∀ i, 0 ≤ x i) ∧
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5=1 ∧ q * x 0 ≤ x 1 ∧ p * x 1 ≤ x 2 ∧ q * x 2 ≤ x 3 ∧
  p * x 3 ≤ x 4 ∧ q * x 4 ≤ x 5 ∧ p * x 5 ≤ x 0

/-- **The largest share of a named bout fixes the entire device.** With positive
role-specific tie penalties (so $0<p,q<1$), put $t=pq$. The maximum frequency of
$(0,2)$ is $L=1/((1+q)(1+t+t^2))$. It is attained only at the six frequencies
$L(1,q,t,qt,t^2,qt^2)$. At that device one reads both penalties from adjacent cells:
$d_2=x_0/x_1-1$ and $d_1=x_1/x_2-1$. The objective is one named matchup; this
device also maximizes the first player's total win share. Cyclic rotations are not
identified with one another.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, considers a device
recommending unequal actions. The named-cell bound and penalty readout are derived here. -/
theorem exposure (p q : ℝ) (lp : p ∈ Set.Ioo 0 1) (lq : q ∈ Set.Ioo 0 1) :
    let t := p * q; let H := (1 + q) * (1 + t + t ^ 2); let L := 1 / H
    let v : Fin 6 → ℝ := ![L, q * L, t * L, q * t * L, t ^ 2 * L, q * t ^ 2 * L]
    IsGreatest {z | ∃ x, legal p q x ∧ x 0=z} L ∧
      (∀ x, legal p q x → (x 0=L ↔ x=v)) ∧
      ∀ x, legal p q x → x 0=L → x 0 / x 1 - 1=1 / q - 1 ∧ x 1 / x 2 - 1=1 / p - 1 := by
  intro t H L v
  have pp := lp.1; have qp := lq.1
  have tp : 0 < t := mul_pos lp.1 lq.1
  have lt : t < 1 := by change p * q < 1; nlinarith only [mul_lt_mul_of_pos_right lp.2 lq.1, lq.2]
  have hp : 0 < H := by dsimp [H]; positivity
  have pos : 0 < L := one_div_pos.mpr hp
  have unit : H * L=1 := by dsimp [L]; field_simp
  have cert : legal p q v := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> dsimp [v] <;> positivity
    · change L + q * L + t * L + q * t * L + t ^ 2 * L + q * t ^ 2 * L=1
      dsimp [H] at unit; linarith only [unit]
    · exact le_rfl
    · dsimp [v, t]; apply le_of_eq; ring
    · dsimp [v]; apply le_of_eq; ring
    · dsimp [v, t]; apply le_of_eq; ring
    · dsimp [v]; apply le_of_eq; ring
    · change p * (q * t ^ 2 * L) ≤ L
      have le := pow_le_one₀ tp.le lt.le (n := 3)
      calc _ = t ^ 3 * L := by dsimp [t]; ring
           _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right le pos.le
  have bound x (f : legal p q x) : x 0 ≤ L ∧ (x 0=L ↔ x=v) := by
    obtain ⟨_, sum, a, b, c, d, e, _⟩ := f
    have b2 : t * x 0 ≤ x 2 := by
      dsimp only [t]; linarith only [mul_le_mul_of_nonneg_left a lp.1.le, b]
    have b3 : q * t * x 0 ≤ x 3 := by linarith only [mul_le_mul_of_nonneg_left b2 lq.1.le, c]
    have b4 : t ^ 2 * x 0 ≤ x 4 := by
      have k := mul_le_mul_of_nonneg_left b3 lp.1.le; dsimp [t] at k ⊢; linarith only [k, d]
    have b5 : q * t ^ 2 * x 0 ≤ x 5 := by linarith only [mul_le_mul_of_nonneg_left b4 lq.1.le, e]
    have tab (z : ℝ) : H * z=z + q * z + t * z + q * t * z + t ^ 2 * z + q * t ^ 2 * z := by
      dsimp [H]; ring
    refine ⟨?_,⟨?_, ?_⟩⟩
    · apply le_of_mul_le_mul_left (a := H) _ hp; rw [tab, unit]
      linarith only [a, b2, b3, b4, b5, sum]
    · intro eq; rw [tab] at unit; funext i; fin_cases i <;> dsimp [v] <;>
        rw [eq] at a b2 b3 b4 b5 sum <;> linarith only [eq, unit, a, b2, b3, b4, b5, sum]
    · rintro rfl; rfl
  refine ⟨⟨⟨v, cert, rfl⟩,
      fun z ⟨x, f, eq⟩ => eq ▸ (bound x f).1⟩, fun x f => (bound x f).2, ?_⟩
  intro x f eq; rw [(bound x f).2.1 eq]
  change L / (q * L) - 1=1 / q - 1 ∧ (q * L) / (t * L) - 1=1 / p - 1
  dsimp only [t]; constructor <;> field_simp [lp.1.ne', lq.1.ne', pos.ne']

end MathlibExt.GameTheory.CyclicBoutExposure
