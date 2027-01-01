/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Order
import Mathlib.Tactic

/-!
# Corner trades in a binary directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan describes a table encoding membership. Here the table is rectangular and the
reader retains signed contrasts instead of returning individual bits.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BalancedRectangleGhostCorners
open Finset

/-- **A signed trade between two opposite corner rectangles.**
Choose row and column upper classes. Add one on their product, subtract one
where both indices lie outside, and leave both mixed products unchanged.
For a difference of binary directories the signs indicate flips, not signed
numbers of stored keys in either directory.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan describes lookup by direct membership tables. Here both indices of a
rectangular directory are named but only four-cell contrasts are compared. -/
def corner {I J : Type*} [DecidableEq I] [DecidableEq J] (R : Finset I) (C : Finset J) (i : I)
    (j : J) : ℤ :=
  (if i∈R then 1 else 0)+(if j∈C then 1 else 0)-1

private theorem mass {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (R : Finset I) (C : Finset J) : (∑ i,∑ j,corner R C i
        j)=(R.card:ℤ)*C.card-(Rᶜ.card:ℤ)*Cᶜ.card := by
  have cell (i : I) (j : J) : corner R C i j=
      (if i∈R then (if j∈C then 1 else 0) else 0)-(if i∈Rᶜ then (if j∈Cᶜ then 1 else 0) else 0)
          := by
    by_cases h : i∈R <;> by_cases g : j∈C <;> simp [corner,h,g]
  have cnt (A : Finset I) (B : Finset J) :
      (∑ i,∑ j,(if i∈A then (if j∈B then (1:ℤ) else 0) else 0))=(A.card:ℤ)*B.card := by
    simp [sum_ite_irrel]
  simp_rw [cell,sum_sub_distrib]; rw [cnt,cnt]

/-- **Equal binary contrasts in both directions permit only a balanced opposite-corner trade.**
On finite row and column sets let the integer cellwise difference lie between
minus one and one. Require a nonzero row change at a named column and a
nonzero column change at a named row; the two comparisons use the indicated
common base cell. Then zero signed difference on every rectangle and zero
total are equivalent to a corner trade on two nonempty proper upper classes,
where the added and removed rectangles have equal cardinality. The test does
not require the arrays to have equal individual row or column sums.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan motivates a membership directory. The binary-entry restriction and the
total, not just a linear contrast identity, determine which two-axis changes can be invisible. -/
theorem classify {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (d : I → J → ℤ) (i k : I) (j l : J) (unit : ∀ r c, -1 ≤ d r c ∧ d r c ≤ 1)
    (active : d i j ≠ d k j ∧ d i j ≠ d i l) :
    ((∀ r s c t,d r c-d r t-d s c+d s t=0) ∧ (∑ r,∑ c,d r c)=0) ↔
      ∃ R : Finset I,∃ C : Finset J,R.Nonempty ∧ Rᶜ.Nonempty ∧ C.Nonempty ∧ Cᶜ.Nonempty ∧
        R.card*C.card=Rᶜ.card*Cᶜ.card ∧ ∀ r c,d r c=corner R C r c := by
  classical
  constructor
  · rintro ⟨rect,total⟩; let f := fun r ↦ d r j; let g := fun c ↦ d i c-d i j
    have rep r c : d r c=f r+g c := by dsimp [f,g]; linarith only [rect r i c j]
    obtain ⟨a,_,amin⟩ := exists_min_image univ f ⟨i,mem_univ _⟩
    obtain ⟨b,_,bmax⟩ := exists_max_image univ f ⟨i,mem_univ _⟩
    obtain ⟨u,_,umin⟩ := exists_min_image univ g ⟨j,mem_univ _⟩
    obtain ⟨v,_,vmax⟩ := exists_max_image univ g ⟨j,mem_univ _⟩
    have F r := And.intro (amin r (mem_univ _)) (bmax r (mem_univ _))
    have G c := And.intro (umin c (mem_univ _)) (vmax c (mem_univ _))
    have diff : f i≠f k ∧ g j≠g l := ⟨active.1,fun h ↦ active.2 (by dsimp [g] at h; omega)⟩
    have step : f b=f a+1 ∧ g v=g u+1 ∧ f a+g u= -1 := by
      have lo := (unit a u).1; have hi := (unit b v).2; rw [rep] at lo hi
      have fi := F i; have fk := F k; have gj := G j; have gl := G l; omega
    let R := univ.filter fun r ↦ f r=f b; let C := univ.filter fun c ↦ g c=g v
    have table r c : d r c=corner R C r c := by
      rw [rep]; have fr := F r; have gc := G c
      by_cases t : f r=f b <;> by_cases h : g c=g v <;> simp [corner,R,C,t,h] <;> omega
    have na : a∈Rᶜ := by simp [R]; omega
    have nu : u∈Cᶜ := by simp [C]; omega
    refine ⟨R,C,⟨b,by simp [R]⟩,⟨a,na⟩,⟨v,by simp [C]⟩,⟨u,nu⟩,?_,table⟩
    simp_rw [table] at total; rw [mass] at total; exact_mod_cast sub_eq_zero.mp total
  · rintro ⟨R,C,_,_,_,_,balance,t⟩; simp_rw [t]; refine ⟨?_,?_⟩
    · intro r s c t; unfold corner; ring
    · rw [mass]; apply sub_eq_zero.mpr; exact_mod_cast balance

end MathlibExt.Combinatorics.BalancedRectangleGhostCorners
