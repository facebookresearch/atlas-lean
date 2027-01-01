/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Joint demand identified by fees on two exclusive vouchers -/

@[expose] public section
namespace MathlibExt.GameTheory.ExclusiveVoucherReadout
open Finset
universe u

/-- **Total surplus lost when two optional transactions cannot both be made.** A finite
population has whole-unit values for each of two transactions. At the quoted integer
fees, a customer may decline either purchase. Under unrestricted redemption the two
nonnegative net surpluses add; with exclusive redemption only the larger can be taken.
Sum the difference over customers, using the same fee for everyone in each market.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares the returns
on feasible choices. Exclusive purchase and the fee observations are specified here. -/
def loss {I : Type*} [Fintype I] (x y : I → ℕ) (p q : ℕ) : ℕ :=
  ∑ i, ((x i - p) + (y i - q) - max (x i - p) (y i - q))

/-- **Exclusive-voucher losses determine exactly the jointly positive demand tails.**
Compare two finite populations, possibly of different sizes, with nonnegative integer
values for both purchases. At every pair of nonnegative integer fees observe the
aggregate loss caused by excluding joint purchase. Its fall when both fees rise by
one equals the headcount strictly above both original fees. Two populations therefore
give the same complete readings exactly when all these joint headcounts agree. In
particular a customer who never values one purchase is invisible even if the other
valuation is arbitrarily large: adding any number of such customers cannot change
these observations. No upper bound shared in advance by the populations is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses feasible payoff
comparisons. Identification under the fee experiment is obtained here. -/
theorem observed {I J : Type u} [Fintype I] [Fintype J] (x y : I → ℕ) (X Y : J → ℕ) :
    let T := fun p q => ∑ i, if p<x i ∧ q<y i then 1 else 0
    let U := fun p q => ∑ j, if p<X j ∧ q<Y j then 1 else 0
    (∀ p q, loss x y p q=T p q + loss x y (p + 1) (q + 1)) ∧
      ((∀ p q, loss x y p q=loss X Y p q) ↔ ∀ p q, T p q=U p q) := by
  classical
  intro T U
  have step {A : Type u} [Fintype A] (f g : A → ℕ) (p q : ℕ) :
      loss f g p q=(∑ i, if p<f i ∧ q<g i then 1 else 0) + loss f g (p + 1) (q + 1) := by
    dsimp [loss]; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    split_ifs <;> omega
  refine ⟨step x y, ?_, ?_⟩
  · intro law p q; have a := step x y p q; have b := step X Y p q
    rw [law, law] at a; dsimp [T, U]; omega
  · intro tail p q
    let M := (∑ i, x i) + (∑ j, X j)
    have left i : x i≤M := le_trans (single_le_sum (fun k _ => Nat.zero_le (x k)) (mem_univ i))
      (Nat.le_add_right ..)
    have right j : X j≤M := le_trans (single_le_sum (fun k _ => Nat.zero_le (X k)) (mem_univ j))
      (Nat.le_add_left ..)
    have recov (k : ℕ) : ∀ a b, M≤a + k → loss x y a b=loss X Y a b := by
      induction k with
      | zero =>
        intro a b z
        have vanish {A : Type u} [Fintype A] (f g : A → ℕ) (hi : ∀ i, f i≤a) : loss f g a b=0 := by
          apply sum_eq_zero; intro i _; rw [Nat.sub_eq_zero_of_le (hi i)]; simp
        rw [vanish x y (fun i => by have h := left i; omega),
          vanish X Y (fun i => by have h := right i; omega)]
      | succ k ih =>
        intro a b z; rw [step x y a b, step X Y a b]
        have h := tail a b; change T a b + _=U a b + _; rw [h, ih (a + 1) (b + 1) (by omega)]
    exact recov M p q (by omega)

end MathlibExt.GameTheory.ExclusiveVoucherReadout
