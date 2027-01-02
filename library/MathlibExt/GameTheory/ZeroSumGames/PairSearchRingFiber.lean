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

/-! # Adjacent-pair inspection on a ring -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairSearchRingFiber
open Finset

/-- **Return from a token hidden between consecutive starting booths.** Number the
booths cyclically. A token at location $i$ is found by either of two starts, $i$ or
$i+1$. A start lottery $x$ therefore finds it with probability $x_i+x_{i+1}$.
Choose the location reward to be the reciprocal of that probability under a reference
lottery $p$ with strictly positive weights. At least two booths are needed so the
starts are distinct; indices are extended periodically around the ring.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
choices. The inspection pairs and their location-dependent rewards are defined here. -/
def earned (p x : ℕ → ℝ) (i : ℕ) := (x i + x (i + 1)) / (p i + p (i + 1))

/-- **An optimal search lottery is identifiable on an odd ring but can vary on an even one.**
Take any ring size $n≥2$ and any strictly positive reference lottery summing to one
on one circuit. Reference and candidate lotteries repeat every $n$ booths. Among
nonnegative normalized candidates the best return guaranteed against every token
location is one. A candidate guarantees one exactly when it differs from the reference
by adding a constant at even booths and subtracting it at odd ones. The constant
must vanish if $n$ is odd; for even $n$ every such shift that is a feasible lottery
qualifies. Some nonzero shift is feasible on every even ring.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The reward design and all security-optimal lotteries are derived here. -/
theorem design (n : ℕ) (many : 2 ≤ n) (p : ℕ → ℝ) (pos : ∀ i, 0 < p i)
    (period : ∀ i, p (i + n) = p i) (mass : (∑ i ∈ range n, p i) = 1) :
    let ok := fun x : ℕ → ℝ => (∀ i, 0≤x i) ∧ (∀ i, x (i + n)=x i) ∧ (∑ i ∈ range n, x i)=1
    let shift := fun (b : ℝ) i => if i % 2=0 then b else -b
    (∀ x, ok x → (∃ i<n, earned p x i≤1) ∧ ((∀ i<n, 1≤earned p x i) ↔
      ∃ b : ℝ, (n % 2=1 → b=0) ∧ ∀ i≤n, x i=p i + shift b i)) ∧
      (n % 2=0 → ∃ x, ok x ∧ x 0≠p 0 ∧ ∀ i<n, 1≤earned p x i) := by
  classical
  intro ok shift
  have adj b i : shift b (i + 1)= -shift b i := by
    dsimp [shift]; split_ifs <;> first | exfalso; omega | ring
  have sum (x : ℕ → ℝ) (per : ∀ i, x (i + n)=x i) :
      (∑ i ∈ range n, (x i + x (i + 1)))=2*∑ i ∈ range n, x i := by
    have z := sum_range_succ' x n; rw [sum_range_succ] at z
    rw [sum_add_distrib]; have e := per 0; rw [zero_add] at e; linarith only [z, e]
  have den i := add_pos (pos i) (pos (i + 1))
  constructor
  · intro x h; have sx := sum x h.2.1; rw [h.2.2] at sx
    have sp := sum p period; rw [mass] at sp
    constructor
    · by_contra! no; have lt i (hi : i ∈ range n) : p i + p (i + 1)<x i + x (i + 1) := by
        exact (one_lt_div (den i)).mp (no i (mem_range.mp hi))
      have z := sum_lt_sum (fun i hi => (lt i hi).le)
        ⟨0, mem_range.mpr (by omega), lt 0 (by simp; omega)⟩
      linarith only [z, sx, sp]
    · constructor
      · intro win; let b := x 0 - p 0
        have lo i (hi : i<n) := (one_le_div (den i)).mp (win i hi)
        have equal i (hi : i<n) : x i + x (i + 1)=p i + p (i + 1) := by
          by_contra ne; have g := lt_of_le_of_ne (lo i hi) (Ne.symm ne)
          have z := sum_lt_sum (fun j hj => lo j (mem_range.mp hj)) ⟨i, mem_range.mpr hi, g⟩
          linarith only [sx, sp, z]
        have form i (hi : i≤n) : x i=p i + shift b i := by
          induction i with
          | zero => simp [shift, b]
          | succ i ih => rw [adj]; linarith only [equal i (by omega), ih (by omega)]
        refine ⟨b, ?_, form⟩; intro odd; have z := form n le_rfl
        have xx := h.2.1 0; have pp := period 0; simp only [zero_add] at xx pp
        dsimp [shift] at z; rw [ite_eq_right (by omega), xx, pp] at z; dsimp [b] at *; linarith
      · rintro ⟨b, _, form⟩ i hi; apply (one_le_div (den i)).2
        rw [form i hi.le, form (i + 1) (by omega), adj]; linarith
  · intro even; have ne : (range n).Nonempty := nonempty_range_iff.mpr (by omega)
    let b := (range n).inf' ne p; have bp : 0<b := (lt_inf'_iff ..).2 (fun i _ => pos i)
    let x := fun i => p (i % n) + shift b (i % n)
    have per i : x (i + n)=x i := by simp [x]
    have simple i (hi : i≤n) : x i=p i + shift b i := by
      rcases lt_or_eq_of_le hi with l|e
      · simp [x, Nat.mod_eq_of_lt l]
      · subst i; have z := period 0; simpa [x, shift, even] using congrArg (fun t => t + b) z.symm
    have agrees i (hi : i<n) : x i + x (i + 1)=p i + p (i + 1) := by
      rw [simple i hi.le, simple (i + 1) (by omega), adj]; ring
    have sm := sum x per
    rw [sum_congr rfl (fun i hi => agrees i (mem_range.mp hi)), sum p period, mass] at sm
    refine ⟨x,⟨?_, per, by linarith only [sm]⟩, ?_, ?_⟩
    · intro i; have z : b≤p (i % n) := inf'_le p (mem_range.mpr (Nat.mod_lt _ (by omega)))
      dsimp [x, shift]; split_ifs <;> linarith only [z, bp]
    · rw [simple 0 (by omega)]; simp [shift, bp.ne']
    · intro i hi; apply (one_le_div (den i)).2; rw [agrees i hi]

end MathlibExt.GameTheory.PairSearchRingFiber
