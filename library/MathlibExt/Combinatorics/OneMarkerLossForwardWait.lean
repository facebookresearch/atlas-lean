/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Adversarial erasure in a forward seed patrol

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, one-sided random trials, p. 19. Vadhan discusses one-sided randomized tests. The circular
patrol gap design with a missing success marker is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OneMarkerLossForwardWait
open Finset

/-- **Squared gap bill after deleting the marker between two adjacent gaps.**
A uniform starting seed waits $0,\ldots,L-1$ ticks in a gap of size $L$.
Thus twice the total waiting time plus the fixed ring length is the sum of
squared gaps. In an alternating layout $x,y$, joining $x_i$ and $y_j$ adds
$2x_i y_j$ to the intact squared bill.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, one-sided random trials, p. 19. Vadhan discusses trials for one-sided tests. This
loss-sensitive forward patrol of successful seeds is defined here. -/
def bill {I : Type*} [Fintype I] (x y : I → ℤ) (i j : I) :=
  (∑ k,((x k)^2+(y k)^2))+2*x i*y j

private def dev (q z : ℤ) := (z-q)*(z-q-1)

private theorem nn (q z : ℤ) : 0≤dev q z := by
  dsimp [dev]; by_cases e : z ≤ q
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- **An alternating level layout minimizes worst mean forward waiting after one loss.**
Let $q>0$ be an integer and take a nonempty finite set of gap pairs. On one shore place equal gaps
$q+d$ with $d$ zero or one. The opposite gaps are $q$ or $q+1$, at least one long. Use the same
total length for all competing positive integer layouts. The largest joined bill of the displayed
layout is attained next to a long gap and is the least possible uniform bound. The proof works for
any permutation joining the gap pairs, in particular for a single ring. Setting $d=0$ or $1$ covers
sparse and dense remainders respectively.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, one-sided random trials, p. 19. Vadhan's independent trials motivate success locations. The
exact minimax one-loss design for a circular patrol over those locations is derived here. -/
theorem optimum {I : Type*} [Fintype I] (s : Equiv.Perm I) (q d : ℤ) (Q : 0 < q)
    (phase : d = 0 ∨ d = 1) (b : I → ℤ)
    (bands : ∀ i, b i = q ∨ b i = q + 1) (o : I) (hit : b o = q + 1) :
    let a := fun _ : I ↦ q+d; let N := ∑ i,(a i+b i); let T := bill a b o o
    (∀ i,bill a b i i≤T ∧ bill a b (s i) i≤T) ∧
      IsLeast {t : ℤ | ∃ x y : I → ℤ,(∑ i,(x i+y i))=N ∧ (∀ i,0<x i ∧ 0<y i) ∧
        ∀ i,bill x y i i≤t ∧ bill x y (s i) i≤t} T := by
  classical
  intro a N T; have hi i : b i≤b o := by rw [hit]; rcases bands i with h|h <;> omega
  have ok i : bill a b i i≤T ∧ bill a b (s i) i≤T := by
    have le := mul_le_mul_of_nonneg_left (hi i) (by dsimp [a]; omega : 0≤2*a i)
    dsimp only [bill,T,a] at *; constructor <;> linarith only [le]
  refine ⟨ok,⟨a,b,rfl,fun i ↦ ⟨by dsimp [a]; omega,by rcases bands i with h|h <;> omega⟩,ok⟩,?_⟩
  rintro t ⟨x,y,tot,_,budget⟩
  have big : (∑ _ : I,(2*q+d))<N := by
    change (∑ _ : I,(2*q+d))<(∑ i,(q+d+b i))
    apply sum_lt_sum (fun i _ ↦ by rcases bands i with h|h <;> omega)
    exact ⟨o,mem_univ _,by omega⟩
  obtain ⟨i,large⟩ : ∃ i,2*q+d+1≤x i+y i := by
    by_contra! no
    have le : (∑ i,(x i+y i))≤∑ _ : I,(2*q+d) :=
      sum_le_sum (fun j _ ↦ by have h := no j; omega)
    omega
  have flat j : dev q (a j)+dev q (b j)=0 := by
    rcases phase with h|h <;> rcases bands j with l|l <;> dsimp [dev,a] <;> rw [h,l] <;> ring
  have identity j : (x j)^2+(y j)^2=((a j)^2+(b j)^2)+
      (2*q+1)*((x j+y j)-(a j+b j))+(dev q (x j)+dev q (y j)) := by
    have h := flat j; dsimp only [dev] at *; linear_combination -h
  have sum := sum_congr (s₁:=(univ : Finset I)) rfl (fun j _ ↦ identity j)
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib] at sum
  have total : (∑ j,x j)+(∑ j,y j)=(∑ j,a j)+(∑ j,b j) := by simpa [N,sum_add_distrib] using tot
  rw [total,sub_self,mul_zero,add_zero] at sum
  have cx := single_le_sum (s:=(univ : Finset I)) (f:=fun j ↦ dev q (x j))
    (fun j _ ↦ nn _ _) (mem_univ i)
  have cy := single_le_sum (s:=(univ : Finset I)) (f:=fun j ↦ dev q (y j))
    (fun j _ ↦ nn _ _) (mem_univ i)
  have bound : 2*(q+d)*(q+1)≤dev q (x i)+dev q (y i)+2*x i*y i := by
    have p := mul_nonneg (sub_nonneg.mpr large) (show 0≤x i+y i+d by omega)
    dsimp only [dev]; rcases phase with h|h <;> subst d <;> nlinarith only [p]
  apply le_trans _ (budget i).1
  dsimp only [T,bill]; rw [hit]; simp only [sum_add_distrib]; rw [sum]
  change _+2*(q+d)*(q+1)≤_; linarith only [bound,cx,cy]

end MathlibExt.Combinatorics.OneMarkerLossForwardWait
