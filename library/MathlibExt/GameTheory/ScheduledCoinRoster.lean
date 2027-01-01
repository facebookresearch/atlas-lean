/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Additive roster selection under date-specific random turns -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ScheduledCoinRoster
open Finset

private def skip (u : ℕ → ℝ) (j i : ℕ) := if i < j then u i else u (i + 1)

/-- **Backward-induction value of a scheduled-coin draft.** With $n$ items available,
the first captain gets the next pick with probability $p_0$, with each scheduled probability
conditional on every preceding history. Taking item $j$ adds its
value $u_j$ to the first team's payoff when that captain picks, and adds nothing when the
opponent picks. Delete the chosen item, preserving relative list order, and advance the
probability schedule by one date. The opponent minimizes the first team's total. Only
the first $n$ values and probabilities are used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 9.1.2, p. 172, describes drafting a
sports roster. The additive game with a prescribed sequence of turn biases is defined here. -/
def value : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | n + 1, p, u =>
    let v := fun j : Fin (n + 1) => value n (fun i => p (i + 1))
          (fun i => if i < j.val then u i else u (i + 1))
    p 0 * univ.sup' univ_nonempty (fun j : Fin (n + 1) => u j + v j)
      +(1 - p 0) * univ.inf' univ_nonempty v

private theorem antiSkip (u : ℕ → ℝ) (ord : Antitone u) (j : ℕ) : Antitone (skip u j) := by
  intro i k le; dsimp [skip]; split_ifs <;> apply ord <;> omega

private theorem skipGain (p u : ℕ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    (∑ i ∈ range n, p i * skip u j i) - (∑ i ∈ range n, p i * u (i + 1))=
      ∑ i ∈ range j, p i * (u i - u (i + 1)) := by
  rw [← sum_sub_distrib]; symm
  calc
    _ = ∑ i ∈ range j, (p i * skip u j i - p i * u (i + 1)) := by
      apply sum_congr rfl; intro i mem; dsimp [skip]; rw [ite_eq_left (mem_range.mp mem)]; ring
    _ = _ := sum_subset (range_mono hj) (fun i _ absent => by
      simp [skip, show ¬i < j by simpa using absent])

/-- **Value and conditional loss from skipping a higher-ranked item.** Order the $n$
remaining items by nonincreasing value. The value is the sum of the rank values weighted
by the scheduled turn probabilities, which hold conditional on every preceding history.
In a roster of size $n+1$, the loss on a first-team
turn from taking rank $j$ instead of rank zero is the sum, over $i<j$, of the adjacent
gap $u_i-u_{i+1}$ times $1-p_{i+1}$. On an opposing turn the corresponding increase in
first-team payoff has weights $p_{i+1}$ instead. Thus a top pick is always optimal, but
the two captains can have different tied picks when future turns are deterministic.
Values may be signed. There is no fixed quota of first-team turns.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 9.1.2, p. 172, gives a team selection
setting. The varying-bias value and the two conditional skipping losses are proved here. -/
theorem ranks (n : ℕ) (p u : ℕ → ℝ) (prob : ∀ i, p i ∈ Set.Icc 0 1) (ord : Antitone u) :
    value n p u=(∑ i ∈ range n, p i * u i) ∧
      ∀ j ≤ n,
        let after := fun k : ℕ =>
          value n (fun i => p (i + 1)) (fun i => if i < k then u i else u (i + 1))
        (u 0 + after 0) - (u j + after j)=(∑ i ∈ range j, (1 - p (i + 1)) * (u i - u (i + 1))) ∧
        after j - after 0=∑ i ∈ range j, p (i + 1) * (u i - u (i + 1)) := by
  have eval k (p u : ℕ → ℝ) (prob : ∀ i, p i ∈ Set.Icc 0 1) (ord : Antitone u) :
      value k p u=∑ i ∈ range k, p i * u i := by
    induction k generalizing p u with
    | zero => simp [value]
    | succ k ih =>
      let V := fun j : Fin (k + 1) => value k (fun i => p (i + 1)) (skip u j)
      have ch (j : Fin (k + 1)) : V j - V 0=∑ i ∈ range j.val, p (i + 1) * (u i - u (i + 1)) := by
        dsimp only [V]; rw [ih _ _ (fun i => prob _) (antiSkip u ord _),
          ih _ _ (fun i => prob _) (antiSkip u ord _)]
        simpa [skip] using skipGain (fun i => p (i + 1)) u k j.val (by omega)
      have lo j : V 0 ≤ V j := by
        have h := sum_nonneg (s := range j.val) (fun i _ =>
          mul_nonneg (prob (i + 1)).1 (sub_nonneg.mpr (ord (by omega : i ≤ i + 1))))
        linarith only [ch j, h]
      have hi (j : Fin (k + 1)) : u j.val + V j ≤ u 0 + V 0 := by
        have h := sum_le_sum (s := range j.val) (fun i _ =>
          mul_le_of_le_one_left (sub_nonneg.mpr (ord (by omega : i ≤ i + 1))) (prob (i + 1)).2)
        have e := sum_range_sub u j.val; rw [sum_sub_distrib] at h e; linarith only [ch j, h, e]
      have mx : univ.sup' univ_nonempty (fun j : Fin (k + 1) => u j.val + V j)=u 0 + V 0 :=
        le_antisymm (sup'_le _ _ (fun j _ => hi j))
          (le_sup' (fun j : Fin (k + 1) => u j.val + V j) (mem_univ 0))
      have mn : univ.inf' univ_nonempty V=V 0 := le_antisymm (inf'_le _ (mem_univ 0))
        (le_inf' _ _ (fun j _ => lo j))
      rw [value]; change p 0 * (univ.sup' univ_nonempty (fun j : Fin (k + 1) => u j.val + V j))
          +(1 - p 0) * (univ.inf' univ_nonempty V)=_
      rw [mx, mn, sum_range_succ']; dsimp only [V]
      rw [ih _ _ (fun i => prob _) (antiSkip u ord _)]
      simp only [Fin.val_zero, skip, Nat.not_lt_zero, ite_false]; ring
  refine ⟨eval n p u prob ord, ?_⟩; intro j hj after
  have ch : after j - after 0=∑ i ∈ range j, p (i + 1) * (u i - u (i + 1)) := by
    change value n _ (skip u j) - value n _ (skip u 0)=_
    rw [eval _ _ _ (fun i => prob _) (antiSkip u ord _),
      eval _ _ _ (fun i => prob _) (antiSkip u ord _)]
    simpa [skip] using skipGain (fun i => p (i + 1)) u n j hj
  refine ⟨?_, ch⟩
  have e := sum_range_sub u j
  have de : (∑ i ∈ range j, (1 - p (i + 1)) * (u i - u (i + 1)))=
      (∑ i ∈ range j, (u i - u (i + 1)))-∑ i ∈ range j, p (i + 1) * (u i - u (i + 1)) := by
    simp_rw [sub_mul, one_mul]; rw [sum_sub_distrib]
  rw [de, sum_sub_distrib]; rw [sum_sub_distrib] at e; linarith only [ch, e]

end MathlibExt.GameTheory.ScheduledCoinRoster
