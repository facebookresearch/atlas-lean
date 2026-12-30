/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Binary distance responses to a random swap

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and substitution distance, pp. 132–134. Vadhan measures relative Hamming distance as a
fraction of word coordinates. This single-swap experiment and inversion of its four local cell
counts are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleSwapDistanceSignature
open Finset
variable {I : Type*} [Fintype I]

/-- **Distance change under a transposition.** Swap the first word's symbols at
sites $i,j$, holding the second word fixed. Only these two coordinates can change their
disagreement contributions. Nominating the same site twice always gives zero change.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and substitution distance, pp. 132–134. Vadhan measures relative Hamming distance by
the fraction of differing coordinates. Here the raw change in the disagreement count is used. -/
def delta (x y : I → Bool) (i j : I) : ℤ :=
  let d := fun a b : Bool ↦ if a=b then (0:ℤ) else 1
  d (x j) (y i)+d (x i) (y j)-d (x i) (y i)-d (x j) (y j)

/-- **A single-swap distance signature identifies two unordered count pairs.**
For fixed binary words, the number of ordered swaps raising their raw distance by two is
twice the product of their two match-cell counts. The lowering count instead uses the two
mismatch cells. Together with length and original distance these figures identify the two
match counts up to exchange, and independently the two mismatch counts up to exchange.
Tied or empty cells require no special convention. The number of zero changes is then fixed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and substitution distance, pp. 132–134. Vadhan measures the fraction of word sites in
disagreement. These swap counts and the exact ambiguities of the four-cell table are proved here.
-/
theorem spectrum (x y : I → Bool) :
    let cell := fun a b : Bool ↦ ∑ i,if x i=a ∧ y i=b then (1:ℤ) else 0
    let how := fun d : ℤ ↦ ∑ i,∑ j,if delta x y i j=d then (1:ℤ) else 0
    let sig := fun a b c d : ℤ ↦ (a+b+c+d,b+c,2*a*d,2*b*c)
    how 2=2*cell false false*cell true true ∧ how (-2)=2*cell false true*cell true false ∧
      ∀ a b c d A B C D : ℤ,sig a b c d=sig A B C D ↔
        ((a=A ∧ d=D) ∨ (a=D ∧ d=A)) ∧ ((b=B ∧ c=C) ∨ (b=C ∧ c=B)) := by
  classical
  intro cell how sig
  let m := fun a b i ↦ if x i=a ∧ y i=b then (1:ℤ) else 0
  have cross (a b c d : Bool) : (∑ i,∑ j,m a b i*m c d j)=cell a b*cell c d := by
    dsimp only [m,cell]; simp only [← mul_sum,← sum_mul]
  have plus i j : (if delta x y i j=2 then (1:ℤ) else 0)=
      m false false i*m true true j+m true true i*m false false j := by
    rcases Bool.eq_false_or_eq_true (x i) with a|a <;>
      rcases Bool.eq_false_or_eq_true (y i) with b|b <;>
      rcases Bool.eq_false_or_eq_true (x j) with c|c <;>
      rcases Bool.eq_false_or_eq_true (y j) with d|d <;>
      norm_num [delta,m,a,b,c,d]
  have minus i j : (if delta x y i j= -2 then (1:ℤ) else 0)=
      m false true i*m true false j+m true false i*m false true j := by
    rcases Bool.eq_false_or_eq_true (x i) with a|a <;>
      rcases Bool.eq_false_or_eq_true (y i) with b|b <;>
      rcases Bool.eq_false_or_eq_true (x j) with c|c <;>
      rcases Bool.eq_false_or_eq_true (y j) with d|d <;>
      norm_num [delta,m,a,b,c,d]
  refine ⟨?_,?_,?_⟩
  · dsimp [how]; simp_rw [plus,sum_add_distrib,cross]; ring
  · dsimp [how]; simp_rw [minus,sum_add_distrib,cross]; ring
  · have pair (u v U V : ℤ) (s : u+v=U+V) (p : u*v=U*V) : (u=U ∧ v=V) ∨ (u=V ∧ v=U) := by
      have z : (u-U)*(u-V)=0 := by linear_combination u*s-p
      rcases mul_eq_zero.mp z with z|z <;> have h := sub_eq_zero.mp z
      · exact Or.inl ⟨h,by omega⟩
      · exact Or.inr ⟨h,by omega⟩
    intro a b c d A B C D; simp only [sig,Prod.mk.injEq]; constructor
    · rintro ⟨l,s,p,q⟩; exact ⟨pair _ _ _ _ (by omega) (by linarith),pair _ _ _ _ s (by linarith)⟩
    · rintro ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ <;>
        simp [add_comm,add_left_comm,mul_comm,mul_left_comm]

end MathlibExt.InformationTheory.SingleSwapDistanceSignature
