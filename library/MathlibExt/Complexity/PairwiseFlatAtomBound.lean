/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # A sharp atom bound from the sign moments of pairwise fair bits -/

@[expose] public section
namespace FlatAtom

/-- **Adjoin a constant-one coordinate to the sign vector of a Boolean sample.**
A false bit has sign one and a true bit sign minus one. The extra coordinate ensures
that on the all-zero atom every one of the $n+1$ entries equals one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Appendix A, §A.3.3–A.3.4, Claim A.17, pp. 453–454,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This sign encoding makes the first two
moments accessible by orthogonality. -/
def sign {I S : Type*} (bits : S → I → Bool) (i : Option I) (s : S) : ℚ :=
  i.elim 1 (fun j => if bits s j then -1 else 1)

/-- **The all-zero mass times the augmented dimension cannot exceed total sample mass.**
Let $n$ be the number of bits in a finite weighted experiment with nonnegative rational
weights. Use the fair pairwise moment conditions: each sign has zero weighted mean and
products of distinct signs have zero mean, expressed together by the augmented Gram matrix.
The unused part of the second moment is exactly the squared sign-sum contribution from
nonzero samples. Thus the all-zero probability is at most $1/(n+1)$ for positive total
weight; the argument does not require full independence of all the bits.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Appendix A, §A.3.3–A.3.4, Claim A.17, pp. 453–454,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives additivity of variance
for pairwise-independent variables. This one-atom bound and its finite squared-residual
identity are derived here. -/
theorem atom {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I] (bits : S → I → Bool)
    (weight : S → ℚ) (nn : ∀ s, 0 ≤ weight s)
    (gram : ∀ i j : Option I, ∑ s, weight s*sign bits i s*sign bits j s=
      if i=j then ∑ s, weight s else 0) :
    let D : ℚ := Fintype.card I+1
    let zero := fun s => ∀ i, bits s i=false
    let z := ∑ s, if zero s then weight s else 0
    let residual := ∑ s, if zero s then 0 else weight s*(∑ i, sign bits i s)^2
    D^2*z+residual=D*(∑ s, weight s) ∧ D*z ≤ ∑ s, weight s := by
  classical
  intro D zero z residual
  have sq (s : S) : weight s*(∑ i, sign bits i s)^2=
      ∑ i, ∑ j, weight s*sign bits i s*sign bits j s := by
    calc
      _ = (∑ i, weight s*sign bits i s)*(∑ j, sign bits j s) := by
        rw [←Finset.mul_sum,pow_two,mul_assoc]
      _ = _ := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  have total : (∑ s, weight s*(∑ i, sign bits i s)^2)=D*∑ s,weight s := by
    simp only [sq]; rw [Finset.sum_comm]
    apply Eq.trans (Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    simp [gram,D]
  have full (s : S) (h : zero s) : (∑ i, sign bits i s)=D := by
    change ∀ i, bits s i=false at h
    simp [Fintype.sum_option,sign,D,h,add_comm]
  have split : D^2*z+residual=D*∑ s,weight s := by
    rw [←total]; dsimp [z,residual]; rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; by_cases h : zero s <;> simp [h,full,mul_comm]
  have nonneg : 0 ≤ residual :=
    Finset.sum_nonneg (fun s _ => by
      split
      · exact le_rfl
      · exact mul_nonneg (nn s) (sq_nonneg _))
  have pos : 0<D := by dsimp [D]; positivity
  exact ⟨split,le_of_not_gt (fun h => by have := mul_lt_mul_of_pos_left h pos; nlinarith)⟩

end FlatAtom
