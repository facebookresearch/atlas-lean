/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Successive elimination in equal-share cost recovery -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EqualSharePeeling

open Finset
variable {I : Type*}

/-- **One round of equal-share offers.** For a finite set $S$ of participants, a nonnegative
target cost $T$, and nonnegative reports $v_i$, keep exactly the participants willing to pay
$T/|S|$. The multiplication test gives the same comparison for nonempty $S$ and leaves the
empty set empty without quoting a price there. Equality keeps the participant.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.1, p. 280, describes the repeated
offers, including the no-sale case. The set-valued round is defined here. -/
def step (T : ℝ) (v : I → ℝ) (S : Finset I) : Finset I :=
  S.filter fun i => T ≤ S.card * v i

private def run (T : ℝ) (v : I → ℝ) (S : Finset I) : ℕ → Finset I
  | 0 => S
  | n + 1 => step T v (run T v S n)

private theorem keeps {T : ℝ} {v : I → ℝ} {S K : Finset I} (hv : ∀ i ∈ K, 0 ≤ v i)
    (incl : K ⊆ S) (feas : ∀ i ∈ K, T ≤ K.card * v i) : K ⊆ step T v S := by
  intro i hi; apply mem_filter.mpr; refine ⟨incl hi, (feas i hi).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card incl) (hv i hi)

private theorem consecutive (T : ℝ) (v : I → ℝ) (S : Finset I) (n : ℕ) :
    run T v S (n + 1) ⊆ run T v S n := filter_subset ..

private theorem settle (T : ℝ) (v : I → ℝ) (S : Finset I) (n : ℕ) :
    (run T v S n).card + n ≤ S.card ∨ run T v S (n + 1) = run T v S n := by
  induction n with
  | zero => exact Or.inl (by simp [run])
  | succ n ih =>
    rcases ih with a | fixed
    · by_cases e : run T v S (n + 1) = run T v S n
      · exact Or.inr (congrArg (step T v) e)
      · have lt := card_lt_card (ssubset_of_subset_of_ne (consecutive T v S n) e)
        exact Or.inl (by omega)
    · exact Or.inr (congrArg (step T v) fixed)

/-- **Largest group at the end of the elimination process.** Start from any finite pool with
nonnegative bids, make simultaneous equal-share offers at a nonnegative cost $T$, and repeat.
After at most the initial number of participants many elimination rounds the next offer removes
nobody. The surviving set contains every feasible self-financing subset of the initial pool,
and itself is feasible. If it is nonempty, charging the equal split recovers exactly $T$.
Here the empty set is feasible by vacuity and corresponds to no sale.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.1 and Exercise 15.b, p. 280, describe
the process and ask for the largest group. The number of simultaneous rounds, the invariant for
all intermediate offers and the empty-set convention are proved here. -/
theorem terminal_coalition (T : ℝ) (hT : 0 ≤ T) (v : I → ℝ) (S : Finset I)
    (hv : ∀ i ∈ S, 0 ≤ v i) :
    let X := fun n => (step T v)^[n] S
    let F := X S.card
    step T v F = F ∧ F ⊆ S ∧ (∀ i ∈ F, T ≤ F.card * v i) ∧
      (∀ K ⊆ S, (∀ i ∈ K, T ≤ K.card * v i) → ∀ n, K ⊆ X n) ∧
      (F.Nonempty → 0 ≤ T / F.card ∧ (F.card : ℝ) * (T / F.card) = T) := by
  intro X F
  have iter (n : ℕ) : X n = run T v S n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (step T v)^[(n + 1)] S = step T v (run T v S n)
      rw [Function.iterate_succ_apply', ← ih]
  have e : step T v F = F := by
    change step T v (X S.card) = X S.card; rw [iter]
    rcases settle T v S S.card with a | h
    · have z : (run T v S S.card).card = 0 := by omega
      rw [card_eq_zero.mp z]; simp [step]
    · exact h
  have sub (n : ℕ) : run T v S n ⊆ S := by
    induction n with
    | zero => exact Subset.rfl
    | succ n ih => exact (consecutive T v S n).trans ih
  refine ⟨e, by change X S.card ⊆ S; rw [iter]; exact sub S.card, ?_, ?_, ?_⟩
  · intro i hi; rw [← e] at hi; exact (mem_filter.mp hi).2
  · intro K KS Kf n; rw [iter]; induction n with
    | zero => exact KS
    | succ n ih => exact keeps (fun i hi => hv i (KS hi)) ih Kf
  · intro ne; have h : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr ne
    exact ⟨div_nonneg hT h.le, by field_simp⟩

/-- **The simultaneous round bound is sharp at every population size.** For $n$ original
bidders numbered from zero, use target one and bids $1/(i+2)$. After round $s$ the survivors
are exactly the first $\max(n-s,0)$ bidders. Each of the first $n$ offers removes just one
bidder, even though all rejection tests in that round use the same old price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.1, p. 280, sets out the offer sequence.
The profile with one rejection per round and the resulting sharp horizon are constructed here. -/
theorem slow_profile (n s : ℕ) :
    (step 1 (fun i : ℕ => 1 / ((i : ℝ) + 2)))^[s] (range n) = range (n - s) := by
  have one (k : ℕ) : step 1 (fun i : ℕ => 1 / ((i : ℝ) + 2)) (range k) = range (k - 1) := by
    ext i; simp only [step, mem_filter, mem_range, card_range]
    have den : (0 : ℝ) < i + 2 := by positivity
    have compare : (1 : ℝ) ≤ k * (1 / ((i : ℝ) + 2)) ↔ i + 2 ≤ k := by
      rw [mul_one_div, le_div_iff₀ den, one_mul]; exact_mod_cast Iff.rfl
    rw [compare]; omega
  induction s with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply', ih, one]; congr 1

end MathlibExt.GameTheory.EqualSharePeeling
