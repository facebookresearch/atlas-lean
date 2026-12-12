/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Largest claims under constrained equal awards -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LargestClaimPooling

open Finset

/-- **Award to a group at a common cutoff.** Each creditor with nonnegative claim $c_i$
gets the smaller of that claim and a common nonnegative cutoff $t$. Their total award is
the sum of these amounts. The estate associated to $t$ is the total across all creditors.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.2, p. 199, defines constrained equal
allocations. The group total is defined here. -/
def total {I : Type*} [Fintype I] (c : I → ℝ) (t : ℝ) := ∑ i, min (c i) t

/-- **Affine lower bounds with an attaining group of smaller creditors.** Partition the
creditors into a nonempty top group of size $m$ and the remaining group $O$. Every top
claim is at least every remaining claim. At any common award cutoff, let $A$ be the total
estate. The top group's award equals the largest, over subsets $S$ of $O$, of
$m(A-\sum_{i\in S} c_i)/(m+|O\setminus S|)$. The subset of remaining claims strictly
below the cutoff attains this maximum. Tied claims can occur on either side of the groups.
The formula also holds algebraically for arbitrary real claims and cutoffs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.2, p. 199, gives the award rule. The
attained affine estate formula for a group of the largest claims is proved here. -/
theorem envelope {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
    (b : I → ℝ) (c : J → ℝ) (ord : ∀ i j, c j ≤ b i) (t : ℝ) :
    let m : ℝ := Fintype.card I; let A := total b t + total c t
    let line := fun (S : Finset J) => m * (A-∑ j ∈ S, c j) / (m + Sᶜ.card)
    let S := univ.filter fun j => c j<t
    IsGreatest (Set.range line) (total b t) ∧ line S=total b t := by
  classical
  intro m A line S
  have pos : 0 < m := by dsimp [m]; exact_mod_cast (Fintype.card_pos (α := I))
  have den (U : Finset J) : (0 : ℝ) < m + Uᶜ.card := by positivity
  have split (U : Finset J) : total c t = (∑ j ∈ U, min (c j) t)+∑ j ∈ Uᶜ, min (c j) t :=
    (sum_add_sum_compl U _).symm
  have top (j) : m * min (c j) t ≤ total b t := by
    have h := sum_le_sum (s := (univ : Finset I)) fun i _ => min_le_min_right t (ord i j)
    simpa [m, total, nsmul_eq_mul] using h
  have le (U : Finset J) : line U ≤ total b t := by
    apply (div_le_iff₀ (den U)).2
    have h := sum_le_sum (s := Uᶜ) fun j _ => top j
    rw [← mul_sum, sum_const, nsmul_eq_mul] at h
    have small := sum_le_sum (s := U) fun j _ => min_le_left (c j) t
    dsimp only [A]; rw [split U]; nlinarith [mul_nonneg pos.le (sub_nonneg.mpr small)]
  have hit : line S=total b t := by
    apply (div_eq_iff (den S).ne').2
    have small (j) (hj : j ∈ S) : min (c j) t=c j := min_eq_left (mem_filter.mp hj).2.le
    have big (j) (hj : j ∈ Sᶜ) : t ≤ c j := by simpa [S] using hj
    have rest (j) (hj : j ∈ Sᶜ) : m * min (c j) t=total b t := by
      have bb (i) : min (b i) t=t := min_eq_right ((big j hj).trans (ord i j))
      simp [min_eq_right (big j hj), total, bb, m, nsmul_eq_mul]
    have eq := sum_congr (s₁ := Sᶜ) rfl rest
    rw [← mul_sum, sum_const, nsmul_eq_mul] at eq
    dsimp only [A]; rw [split S, sum_congr rfl small]; linarith
  exact ⟨⟨⟨S, hit⟩, by rintro _ ⟨U, rfl⟩; exact le U⟩, hit⟩

/-- **The largest claimants' combined award is convex under mixtures of estate sizes.** Keep all
claims fixed and let a nonempty top group weakly outrank every remaining creditor in claim
size. For two estates and any convex mixture of them, dividing the mixed estate by the
constrained-equal rule gives this group at most the same mixture of its separate awards.
Here each estate is represented by a cutoff whose total awards exhaust it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.2, p. 199, defines the cutoff allocation.
The comparison for mixtures of estates is proved here. -/
theorem pooling {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] (b : I → ℝ) (c : J → ℝ)
    (ord : ∀ i j, c j ≤ b i) (x y t p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    let A := fun s => total b s + total c s
    A t=p * A x + (1 - p) * A y → total b t ≤ p * total b x + (1 - p) * total b y := by
  classical
  intro A mix; let S := univ.filter fun j => c j<t
  let f := fun a : ℝ => (Fintype.card I : ℝ) * (a-∑ j ∈ S, c j) / ((Fintype.card I : ℝ) + Sᶜ.card)
  have lower (z) : f (A z) ≤ total b z := (envelope b c ord z).1.2 ⟨S, rfl⟩
  have eq : f (A t)=total b t := (envelope b c ord t).2
  have linear : f (A t)=p * f (A x) + (1 - p) * f (A y) := by rw [mix]; dsimp [f]; ring
  rw [← eq, linear]; exact add_le_add (mul_le_mul_of_nonneg_left (lower x) hp.1)
    (mul_le_mul_of_nonneg_left (lower y) (sub_nonneg.mpr hp.2))

end MathlibExt.GameTheory.LargestClaimPooling
