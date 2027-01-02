/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Vote transfers for a plurality co-winner -/

@[expose] public section
namespace MathlibExt.GameTheory.PluralityTransferBudget

open Finset

/-- **One-way plurality transfers.** A designated candidate starts with $a$ votes. Rival $i$
has $b_i$, of which $x_i$ are reassigned to the designated candidate. The resulting target
tally is $a+\sum x_i$, so a tie for highest tally suffices. Every reassigned vote costs one;
no new voter enters. Only transfers directly to the target are considered.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, describes plurality.
The vote-transfer feasibility test is defined here. -/
def CanWin {I : Type*} [Fintype I] (a : ℕ) (b : I → ℕ) (k : ℕ) := ∃ x : I → ℕ,
  (∀ i, x i ≤ b i) ∧ (∑ i, x i) ≤ k ∧ ∀ i, b i - x i ≤ a+∑ j, x j

private theorem fill {I : Type*} [Fintype I] (m : I → ℕ) (K : ℕ) (room : K ≤ ∑ i, m i) :
    ∃ z : I → ℕ, (∀ i, z i ≤ m i) ∧ (∑ i, z i)=K := by
  classical
  have aux (S : Finset I) (k : ℕ) (bound : k ≤ ∑ i ∈ S, m i) :
      ∃ z : I → ℕ, (∀ i, z i ≤ m i) ∧ (∑ i ∈ S, z i)=k := by
    induction S using Finset.induction_on generalizing k with
    | empty =>
      have h : k=0 := by simpa using bound
      exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [h]⟩
    | @insert i S no ih =>
      rw [sum_insert no] at bound
      obtain ⟨v, ok, sum⟩ := ih (k - m i) (by omega)
      let z := Function.update v i (min k (m i))
      refine ⟨z, ?_, ?_⟩
      · intro j; by_cases eq : j=i <;> simp [z, eq, ok]
      · have e : (∑ j ∈ S, z j) = ∑ j ∈ S, v j := by
          apply sum_congr rfl; intro j hj
          have neq : j ≠ i := fun eq => no (eq ▸ hj)
          exact Function.update_of_ne neq ..
        rw [sum_insert no, e, sum]; dsimp [z]; rw [Function.update_self]; omega
  exact aux univ K room

/-- **Exact transfer budget.** With at most $k$ transfers the target can win outright or tie for
first precisely when $\sum_i\max(0,b_i-a-k)≤k$. The test still applies when $k$ exceeds all rival
votes together; in that case moving every rival vote suffices. For any feasible budget no more than
the smaller of $k$ and the total rival tally need be moved.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, gives plurality's tally
rule. The multi-rival transfer test and its attainment are proved here. -/
theorem budget {I : Type*} [Fintype I] (a : ℕ) (b : I → ℕ) (k : ℕ) :
    CanWin a b k ↔ (∑ i, (b i - (a + k))) ≤ k := by
  constructor
  · rintro ⟨x, _, total, win⟩
    refine le_trans (sum_le_sum (fun i _ => ?_)) total; have := win i; omega
  · intro test; by_cases room : k ≤ ∑ i, b i
    · let m := fun i => b i - (a + k); let r := fun i => b i - m i
      have per (i) : m i + r i=b i := by dsimp [r, m]; omega
      have mass : (∑ i, m i) + (∑ i, r i)=∑ i, b i := by rw [← sum_add_distrib]; simp_rw [per]
      obtain ⟨z, cap, used⟩ := fill r (k-∑ i, m i) (by omega)
      let x := fun i => m i + z i; have eq : (∑ i, x i)=k := by
        dsimp [x]; rw [sum_add_distrib, used]; change (∑ i, m i) ≤ k at test; omega
      refine ⟨x, ?_, eq.le, ?_⟩
      · intro i; have h := cap i; dsimp [r, m] at h; dsimp [x, m]; omega
      · intro i; rw [eq]; dsimp [x, m]; omega
    · exact ⟨b, fun _ => le_rfl, (le_of_not_ge room), by simp⟩

/-- **Subset lower bounds certify the minimum.** The budget $k$ suffices if and only if
every subset $S$ of rival candidates satisfies $\sum_{i∈S} b_i≤|S|a+(|S|+1)k$. For a
positive feasible $k$, it is the least budget exactly when one subset violates its bound
at $k-1$. Here $k-1$ denotes the preceding natural number under the positive-budget
hypothesis. This supplies a lower-bound witness without listing possible vote transfers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, specifies plurality.
The rival-subset characterization and optimality witness are proved here. -/
theorem dual {I : Type*} [Fintype I] (a : ℕ) (b : I → ℕ) (k : ℕ) :
    let test := fun n => ∀ S : Finset I, (∑ i ∈ S, b i) ≤ S.card * a + (S.card + 1) * n
    (CanWin a b k ↔ test k) ∧ (0 < k → CanWin a b k →
      (IsLeast {n | CanWin a b n} k ↔
        ∃ S : Finset I, S.card * a + (S.card + 1) * (k - 1) < ∑ i ∈ S, b i)) := by
  classical
  intro test; have spec (n) : CanWin a b n ↔ test n := by
    rw [budget]; constructor
    · intro h S
      have z := sum_le_sum (s := S) fun i _ => (show b i ≤ a + n + (b i - (a + n)) by omega)
      rw [sum_add_distrib, sum_const, nsmul_eq_mul] at z
      have cap := sum_le_sum_of_subset_of_nonneg (f := fun i => b i - (a + n)) (subset_univ S)
        (by simp)
      nlinarith
    · intro all; let S := univ.filter (fun i => a + n < b i); have h := all S
      have eq : (∑ i, (b i - (a + n))) = ∑ i ∈ S, (b i - (a + n)) := by
        dsimp [S]; rw [sum_filter]; apply sum_congr rfl; intro i _; split_ifs <;> omega
      have sum : (∑ i ∈ S, b i) = (∑ i ∈ S, (b i - (a + n))) + S.card * (a + n) := by
        have c : S.card * (a + n) = ∑ _i ∈ S, (a + n) := by simp
        rw [c,← sum_add_distrib]; apply sum_congr rfl; intro i hi
        have := (mem_filter.mp hi).2; omega
      rw [eq]; nlinarith
  refine ⟨spec k, ?_⟩; intro pos ok; constructor
  · intro least; by_contra! all; have feasible := (spec (k - 1)).2 all
    have le := least.2 feasible; omega
  · rintro ⟨S, no⟩; refine ⟨ok, ?_⟩; intro z yes; by_contra! small; have h := (spec z).1 yes S
    have mono := Nat.mul_le_mul_left (S.card + 1) (show z ≤ k - 1 by omega); omega

end MathlibExt.GameTheory.PluralityTransferBudget
