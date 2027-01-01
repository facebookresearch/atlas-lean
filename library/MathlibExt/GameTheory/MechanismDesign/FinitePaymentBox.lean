/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.Menus
import Mathlib.Tactic

/-! # Payments on a discrete type space -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FinitePaymentBox

open Finset

/-- **Truthful finite menu.** For indices zero through $n$, let $v_i$ be a real value, $q_i$
an allocated quantity and $p_i$ a payment. A type may select any posted report; utility is
value times quantity less the payment. The predicate compares each type with all reports. It is
the single-agent table predicate `IsTruthful` for the types $0,…,n$ and the entries $(q_i,p_i)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.10, pp. 286–287, asks about truthful
reports with continuous nonnegative values. This finite menu convention is defined here. -/
abbrev Truthful (n : ℕ) (v q p : ℕ → ℝ) : Prop :=
  MechanismDesign.FiniteSynthesis.IsTruthful
    (fun (i : Fin (n + 1)) (e : ℝ × ℝ) => v i * e.1 - e.2) (fun i => (q i, p i))

private lemma truthful_le_iff (n : ℕ) (v q p : ℕ → ℝ) :
    Truthful n v q p ↔ ∀ i ≤ n, ∀ j ≤ n, v i * q j - p j ≤ v i * q i - p i :=
  ⟨fun h i hi j hj => h ⟨i, by omega⟩ ⟨j, by omega⟩,
    fun h i j => h i (by omega) j (by omega)⟩

/-- **Independent adjacent payment intervals.** Consider a single-parameter menu on indices
$0$ through $n$ with increasing real values and weakly increasing real quantities. All
truth-telling inequalities hold exactly when each adjacent price rise is between the quantity
rise multiplied by the lower value and by the upper value. Equal quantities force equal prices.
No constraint on the common baseline payment is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.10, pp. 286–287, asks for an integral
payment identity on a continuous value range. The independent intervals for a finite range
and the sufficiency of neighboring comparisons are proved here. -/
theorem truthful_iff (n : ℕ) (v q p : ℕ → ℝ) (hv : Monotone v) (hq : Monotone q) :
    Truthful n v q p ↔ ∀ k < n, p (k + 1) - p k ∈
      Set.Icc (v k * (q (k + 1) - q k)) (v (k + 1) * (q (k + 1) - q k)) := by
  rw [truthful_le_iff]
  constructor
  · intro h k hk; exact ⟨by linarith [h k (by omega) (k + 1) (by omega)],
      by linarith [h (k + 1) (by omega) k (by omega)]⟩
  · intro box
    have pair (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) :
        v i * (q j - q i) ≤ p j - p i ∧ p j - p i ≤ v j * (q j - q i) := by
      induction j, hij using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have old := ih (by omega); have new := box j (by omega)
        have u := mul_le_mul_of_nonneg_right (hv hj) (sub_nonneg.mpr (hq (Nat.le_succ j)))
        have w := mul_le_mul_of_nonneg_right (hv (Nat.le_succ j)) (sub_nonneg.mpr (hq hj))
        exact ⟨by linarith [old.1, new.1], by linarith [old.2, new.2]⟩
    intro i hi j hj; rcases le_total i j with e|e
    · linarith [(pair i j e hj).1]
    · linarith [(pair j i e hi).2]

/-- **Sharp width of the normalized price set.** With weakly increasing real types and
quantities on indices $0$ through $n$, set the payment at index 0 to zero ($p_0 = 0$).
At every index $k≤n$ the smallest and largest truthful payments are the left and right sums
of value times quantity increment. One schedule realizes all lower endpoints and another all
upper endpoints. Their difference is the sum of products of the local type gaps and quantity gaps.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.10, pp. 286–287, asks for payment
uniqueness up to a constant on the nonnegative reals. The discrete endpoint schedules and
sharp width for a normalized finite menu are proved here. -/
theorem endpoint_prices (n : ℕ) (v q : ℕ → ℝ) (hv : Monotone v) (hq : Monotone q) :
    let L := fun k => ∑ j ∈ range k, v j * (q (j + 1) - q j)
    let U := fun k => ∑ j ∈ range k, v (j + 1) * (q (j + 1) - q j)
    Truthful n v q L ∧ Truthful n v q U ∧ ∀ k ≤ n,
      let P := {r : ℝ | ∃ p, Truthful n v q p ∧ p 0 = 0 ∧ p k = r}
      IsLeast P (L k) ∧ IsGreatest P (U k) ∧
        U k - L k = ∑ j ∈ range k, (v (j + 1) - v j) * (q (j + 1) - q j) := by
  intro L U
  have lo (k : ℕ) : L (k + 1) = L k + v k * (q (k + 1) - q k) := sum_range_succ ..
  have up (k : ℕ) : U (k + 1) = U k + v (k + 1) * (q (k + 1) - q k) := sum_range_succ ..
  have gap (k : ℕ) := mul_le_mul_of_nonneg_right (hv (Nat.le_succ k))
    (sub_nonneg.mpr (hq (Nat.le_succ k)))
  have hl := (truthful_iff n v q L hv hq).2 (fun k _ => by rw [lo]; simpa using gap k)
  have hu := (truthful_iff n v q U hv hq).2 (fun k _ => by rw [up]; simpa using gap k)
  refine ⟨hl, hu, ?_⟩; intro k hk P
  have bounds (p : ℕ → ℝ) (hp : Truthful n v q p) (z : p 0 = 0) :
      L k ≤ p k ∧ p k ≤ U k := by
    induction k with
    | zero => simp [L, U, z]
    | succ k ih =>
      have b := (truthful_iff n v q p hv hq).1 hp k (by omega)
      obtain ⟨a, c⟩ := ih (by omega); rw [lo, up]; exact ⟨by linarith [b.1], by linarith [b.2]⟩
  refine ⟨⟨⟨L, hl, by simp [L], rfl⟩, ?_⟩,⟨⟨U, hu, by simp [U], rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, z, rfl⟩; exact (bounds p hp z).1
  · rintro _ ⟨p, hp, z, rfl⟩; exact (bounds p hp z).2
  · dsimp [L, U]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring

end MathlibExt.GameTheory.FinitePaymentBox
