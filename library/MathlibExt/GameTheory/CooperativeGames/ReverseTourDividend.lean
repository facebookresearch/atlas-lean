/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Fair last-arrival credit on a randomly cut bidirectional tour -/

@[expose] public section
namespace MathlibExt.GameTheory.ReverseTourDividend
open Finset

/-- **Number of cut-and-direction tickets that award the dividend to member $i$.**
The required members occur in cyclic order and consecutive gaps are positive, counting
starting positions up to the next member. Clockwise cuts credit one bordering member of
the cut's gap; counterclockwise cuts credit the other. Thus a member receives one ticket
from each position in each of its two neighboring gaps. All tickets have the same
probability, so these counts describe the fair direction coin. Only one dividend,
payable once all required members have arrived, is allocated; no assumption about the
values of other coalitions is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares coalition
shares. The cut-and-direction experiment and its ticket counts are specified here. -/
def tickets (g : ℕ → ℕ) (i : ℕ) := g i + g (i + 1)

/-- **Unequally spaced members can all get equal credit exactly on certain even tours.**
Fix the number $k≥3$ of required members and the full tour length $N$. If every member
has equal credit on an uneven layout, then with a uniform cut and a direction coin
independent of the cut, allowing any fixed clockwise probability, the coin is
necessarily fair and the gap sizes alternate. For odd $k$ these sizes coincide. Positive
*unequal* gaps giving equal credit exist exactly when $k=2s$ and $N=sz$ for an integer
$z≥3$. This is an inverse design constraint on the tour, not an assumption that all
permutations are equally probable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, considers sharing
coalition value. The exact feasibility of uneven fair tours is derived here. -/
theorem tours (k N : ℕ) (many : 3 ≤ k) :
    let valid := fun g : ℕ → ℕ => (∀ i, 0<g i ∧ g (i + k)=g i) ∧ (∑ i ∈ range k, g i)=N
    let fair := fun g => ∀ i, tickets g i=tickets g 0
    let pay := fun (g : ℕ → ℕ) (p : ℝ) i => p * g i + (1 - p) * g (i + 1)
    (∀ g p, valid g → g 0≠g 1 → (∀ i, pay g p i=pay g p 0) → p=1 / 2 ∧
      ∀ i, g (2 * i)=g 0 ∧ g (2 * i + 1)=g 1) ∧
      ((∃ g, valid g ∧ fair g ∧ g 0≠g 1) ↔ ∃ s z : ℕ, 2≤s ∧ 3≤z ∧ k=2 * s ∧ N=s * z) := by
  intro valid fair pay
  have shape (g : ℕ → ℕ) (fine : fair g) i : g (2 * i)=g 0 ∧ g (2 * i + 1)=g 1 := by
    have step j : g (j + 2)=g j := by
      have a := fine j; have b := fine (j + 1)
      change g j + g (j + 1)=tickets g 0 at a
      change g (j + 1) + g (j + 2)=tickets g 0 at b; omega
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, step, show 2 * i + 2 + 1=2 * i + 1 + 2 by omega, step]; exact ih
  have sum (g : ℕ → ℕ) (fine : fair g) s : (∑ i ∈ range (2 * s), g i)=s * (g 0 + g 1) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, (shape g fine s).1, (shape g fine s).2]
      ring
  refine ⟨?_, ?_⟩
  · intro g p ok uneven balanced
    let diff := fun i : ℕ => (g i : ℝ) - g (i + 1)
    let V := ∑ i ∈ range k, (diff i) ^ 2
    have nz : diff 0≠0 := sub_ne_zero.mpr (by exact_mod_cast uneven)
    have vp : 0<V := (sq_pos_of_ne_zero nz).trans_le (single_le_sum
      (f := fun i => (diff i) ^ 2) (fun i _ => sq_nonneg _) (mem_range.mpr (show 0<k by omega)))
    have at0 := (ok.1 0).2; have at1 := (ok.1 1).2
    rw [zero_add] at at0; rw [Nat.add_comm 1 k] at at1
    have cyc : diff k=diff 0 := by dsimp [diff]; rw [at0, at1]
    have shift : (∑ i ∈ range k, (diff (i + 1)) ^ 2)=V := by
      have eq := sum_range_succ (fun i => (diff i) ^ 2) k
      rw [sum_range_succ', cyc] at eq; dsimp [V]; linarith only [eq]
    have id i : p ^ 2 * (diff i) ^ 2=(1 - p) ^ 2 * (diff (i + 1)) ^ 2 := by
      have a := balanced i; have b := balanced (i + 1)
      have eq : p * diff i= -((1 - p) * diff (i + 1)) := by
        dsimp [diff]; dsimp [pay] at a b; linarith only [a, b]
      rw [← mul_pow, eq, neg_sq, mul_pow]
    have sums := sum_congr (s₁ := range k) rfl (fun i _ => id i)
    rw [← mul_sum,← mul_sum, shift] at sums
    change p ^ 2 * V=(1 - p) ^ 2 * V at sums
    have pp : p=1 / 2 := by have z := mul_right_cancel₀ vp.ne' sums; nlinarith only [z]
    refine ⟨pp, shape g ?_⟩; intro i; have e := balanced i; rw [pp] at e; dsimp [pay] at e
    change g i + g (i + 1)=g 0 + g 1
    exact_mod_cast (show (g i : ℝ) + g (i + 1)=g 0 + g 1 by linarith only [e])
  constructor
  · rintro ⟨g, ok, fine, ne⟩
    have cyc := (ok.1 0).2; rw [zero_add] at cyc
    have pair := shape g fine (k / 2)
    have even : k=2 * (k / 2) := by
      by_contra no
      have eq : k=2 * (k / 2) + 1 := by omega
      rw [eq] at cyc; exact ne (cyc.symm.trans pair.2)
    have a := (ok.1 0).1; have b := (ok.1 1).1
    refine ⟨k / 2, g 0 + g 1, by omega, by omega, even, ?_⟩
    calc
      N = ∑ i ∈ range k, g i := ok.2.symm
      _ = _ := by
        conv_lhs => rw [even]
        exact sum g fine _
  · rintro ⟨s, z, _, room, eq, length⟩
    let g := fun i : ℕ => if i % 2=0 then 1 else z - 1
    have parity i : (i + k) % 2=i % 2 := by omega
    have fine : fair g := by
      intro i; dsimp [tickets, g]; split_ifs <;> omega
    refine ⟨g,⟨fun i => ⟨by dsimp [g]; split_ifs <;> omega, by dsimp [g]; rw [parity]⟩, ?_⟩,
      fine, by dsimp [g]; omega⟩
    rw [eq, sum g fine, length]; congr 1; dsimp [g]; omega

end MathlibExt.GameTheory.ReverseTourDividend
