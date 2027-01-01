/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Reconstructing cycle play from nonzero pure-row receipts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CyclePayoffDrift
open Finset

/-- **A row player's receipt on a directed cycle.** For $n\ge 1$ there are $n+1$ vertices
numbered from zero. Row $i$ earns edge weight $w_i$ if the column is its successor, loses
$w_i$ if the column is itself, and earns zero otherwise. At the last vertex the successor
is zero. On the singleton cycle ($n=0$), the gain and loss cancel.
The column law is recorded only on the actual vertices; the formula averages the
row payoff under that law, not under a presumed equilibrium strategy.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.17, p. 53, gives a directed-graph
matching-pennies payoff. The cyclic receipt convention is specified here. -/
def receipt (n : ℕ) (w x : ℕ → ℝ) (i : ℕ) := w i * ((if i=n then x 0 else x (i + 1)) - x i)

/-- **One unquoted row and the whole column law are determined by the other receipts.**
Assume positive edge weights and at least one nonzero quoted receipt among rows $i<n$.
Write $s_t=\sum_{i<t}g_i/w_i$ and $b=(1-\sum_{t≤n}s_t)/(n+1)$. The quoted rows fit a
probability law exactly when every $b+s_t$ is nonnegative. Its weight at vertex $t$ is
then $b+s_t$ and its unquoted closing receipt is $-w_n s_n$. An additional closing quote
is compatible exactly at that value. Every fitted law gives unequal weights to the two
ends of the specified nonzero row; no zero-drift minimax assertion is included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.17, p. 53, asks about the value of
a weighted graph game. The nonstationary cycle realization test is derived here. -/
theorem recover (n j : ℕ) (w g : ℕ → ℝ) (pos : ∀ i ≤ n, 0 < w i)
    (inside : j < n) (observed : g j ≠ 0) :
    let s := fun t => ∑ i ∈ range t, g i / w i
    let b := (1 - (∑ i ∈ range (n + 1), s i)) / ((n : ℝ) + 1)
    let X := fun i => b + s i; let valid := ∀ i ≤ n, 0 ≤ X i
    let fits := fun x => (∑ i ∈ range (n + 1), x i)=1 ∧ (∀ i ≤ n, 0 ≤ x i) ∧
      ∀ i < n, receipt n w x i=g i
    (∀ x, fits x ↔ valid ∧ ∀ i ≤ n, x i=X i) ∧
      (∀ last, (∃ x, fits x ∧ receipt n w x n=last) ↔ valid ∧ last= -w n * s n) ∧
      ∀ x, fits x → x (j + 1) ≠ x j := by
  intro s b X valid fits
  have sp i : s (i + 1)=s i + g i / w i := sum_range_succ ..
  have s0 : s 0=0 := by simp [s]
  have den : (n : ℝ) + 1 ≠ 0 := by positivity
  have mass : b * ((n : ℝ) + 1)=1 - (∑ i ∈ range (n + 1), s i) := div_mul_cancel₀ _ den
  have sumX : (∑ i ∈ range (n + 1), X i)=1 := by
    dsimp only [X]; rw [sum_add_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith only [mass]
  have ids x (f : fits x) : ∀ i ≤ n, x i=X i := by
    have path i (lim : i ≤ n) : x i=x 0 + s i := by
      induction i with
      | zero => rw [s0, add_zero]
      | succ k ih =>
        have kn : k < n := by omega
        have v := f.2.2 k kn; dsimp [receipt] at v; rw [ite_eq_right kn.ne] at v
        have leg : x (k + 1) - x k=g k / w k :=
          (eq_div_iff (pos k kn.le).ne').2 (by linarith only [v])
        rw [sp]; linarith only [leg, ih (by omega)]
    have e : (∑ i ∈ range (n + 1), x i)=(∑ i ∈ range (n + 1), (x 0 + s i)) := by
      apply sum_congr rfl; intro i mem; exact path i (by have := mem_range.mp mem; omega)
    rw [sum_add_distrib, f.1] at e
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at e
    have start : x 0=b := by apply mul_right_cancel₀ den; linarith only [mass, e]
    intro i lim; dsimp [X]; linarith only [path i lim, start]
  have char x : fits x ↔ valid ∧ ∀ i ≤ n, x i=X i := by
    constructor
    · intro f; have eq := ids x f; refine ⟨?_, eq⟩; intro i lim; rw [← eq i lim]; exact f.2.1 i lim
    · rintro ⟨ok, eq⟩; refine ⟨?_, fun i h => eq i h ▸ ok i h, ?_⟩
      · rw [← sumX]; exact sum_congr rfl (fun i h => eq i (by have := mem_range.mp h; omega))
      · intro i h; dsimp [receipt]; rw [ite_eq_right h.ne, eq i h.le, eq (i + 1) (by omega)]
        dsimp [X]; rw [sp]; field_simp [(pos i h.le).ne']; ring
  have close x (f : fits x) : receipt n w x n= -w n * s n := by
    dsimp [receipt]; rw [ite_eq_left rfl, ids x f 0 (Nat.zero_le _), ids x f n le_rfl]
    dsimp [X]; rw [s0]; ring
  refine ⟨char, ?_, ?_⟩
  · intro last; constructor
    · rintro ⟨x, h, e⟩; exact ⟨((char x).1 h).1, e.symm.trans (close x h)⟩
    · rintro ⟨ok, rfl⟩; have h := (char X).2 ⟨ok, fun _ _ => rfl⟩; exact ⟨X, h, close X h⟩
  · intro x h eq; have v := h.2.2 j inside; dsimp [receipt] at v
    rw [ite_eq_right inside.ne, eq, sub_self, mul_zero] at v; exact observed v.symm

end MathlibExt.GameTheory.CyclePayoffDrift
