/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Return probabilities under switching walk kernels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks, pp. 35–37; §4.3.2.1, walk squaring, pp. 105–106. Vadhan represents walk
steps and their squares by matrices. The coupled switching comparison and its zero-loss classes
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CoupledKernelReturnEnergy
open Finset
variable {I S : Type*} [Fintype I] [Fintype S]

/-- **Total two-tick return score.** For row-stochastic $A$ and $B$, take the first
step with table $A$ and the second with $B$. Sum over starting sites the probability of
returning to that same site.
The score is a sum of diagonal entries, not an average under a stationary initial law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks, pp. 35–37; §4.3.2.1, walk squaring, pp. 105–106. Vadhan describes walks and
their squares by transition matrices. The two-table return comparison is defined here. -/
def back (A B : I → I → ℝ) := ∑ i,∑ j,A i j*B j i

/-- **Switching loss for a balanced coupling of reversible tables.** Each table is
reversible for the same strictly positive site weights. A joint nonnegative array of first
and second table choices has matching marginals but need not be symmetric. Comparing a
repeated first table to the actual switch, twice the lost return score is the sum, weighted by
the switching array, of weighted squared entry differences. No loss occurs exactly when
every positive-weight switch
joins identical tables. The identity only needs detailed balance, not row normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks, pp. 35–37; §4.3.2.1, walk squaring, pp. 105–106. Vadhan describes
transition powers. This comparison with coupled table choices and the equality classes are proved
here. -/
theorem loss (K : S → I → I → ℝ) (w : I → ℝ) (pos : ∀ i, 0 < w i)
    (rev : ∀ s i j, w i * K s i j = w j * K s j i) (u : S → S → ℝ)
    (nn : ∀ a b, 0 ≤ u a b) (bal : ∀ a, (∑ b, u a b) = ∑ b, u b a) :
    let same := ∑ a,∑ b,u a b*back (K a) (K a)
    let swap := ∑ a,∑ b,u a b*back (K a) (K b)
    let E := fun a b ↦ ∑ i,∑ j,(w i/w j)*(K a i j-K b i j)^2
    2*(same-swap)=(∑ a,∑ b,u a b*E a b) ∧ swap ≤ same ∧
      (same=swap ↔ ∀ a b,0 < u a b → K a=K b) := by
  classical
  intro same swap E
  have localE a b : E a b=back (K a) (K a)+back (K b) (K b)-2*back (K a) (K b) := by
    dsimp only [E,back]; simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    field_simp [(pos j).ne']; linear_combination (K a i j)*rev a i j+(K b i j-2*K a i j)*rev b i j
  have balance : (∑ a,∑ b,u a b*back (K b) (K b))=same := by
    rw [sum_comm]; simp_rw [← sum_mul]; dsimp only [same]; simp_rw [← sum_mul,bal]
  have en : (∑ a,∑ b,u a b*E a b)=2*(same-swap) := by
    simp_rw [localE,mul_sub,mul_add,mul_left_comm (u _ _) 2,sum_sub_distrib,
      sum_add_distrib,← mul_sum]
    rw [balance]; change same+same-2*swap=_; ring
  have point a b i j : 0 ≤ (w i/w j)*(K a i j-K b i j)^2 :=
    mul_nonneg (div_nonneg (pos i).le (pos j).le) (sq_nonneg _)
  have non a b : 0 ≤ E a b := sum_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ point a b i j))
  have term a b := mul_nonneg (nn a b) (non a b)
  have z := sum_nonneg (s := univ) (fun a _ ↦ sum_nonneg (s := univ) (fun b _ ↦ term a b))
  rw [en] at z; refine ⟨en.symm,by linarith only [z],⟨?_,?_⟩⟩
  · intro eq a b p; have zero := en; rw [eq,sub_self,mul_zero] at zero
    have row := (sum_eq_zero_iff_of_nonneg (fun a _ ↦ sum_nonneg (fun b _ ↦ term a b))).mp zero
    have cell := (sum_eq_zero_iff_of_nonneg (fun b _ ↦ term a b)).mp
      (row a (mem_univ a)) b (mem_univ b)
    have e := (mul_eq_zero.mp cell).resolve_left p.ne'; funext i j
    have cells := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ point a b i j))).mp e
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ point a b i j)).mp
      (cells i (mem_univ i)) j (mem_univ j)
    have sq := (mul_eq_zero.mp h).resolve_left (div_pos (pos i) (pos j)).ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp sq)
  · intro eq; dsimp only [same,swap]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
    rcases (nn a b).eq_or_lt with e|e; · rw [← e,zero_mul,zero_mul]
    rw [eq a b e]

end MathlibExt.Probability.CoupledKernelReturnEnergy
