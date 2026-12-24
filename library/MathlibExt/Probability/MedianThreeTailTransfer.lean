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
# Tail transfer under a median of three

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Proposition 2.22, pp. 22–23; §2.3.1, Computational Problem 2.23, p. 24. Vadhan proves a
complexity-theoretic error-amplification statement by Boolean majority. This calculation treats
the median of real reports and keeps the two tails of a closed acceptance interval separate.
-/

@[expose] public section
namespace MathlibExt.Probability.MedianThreeTailTransfer
open Finset

/-- **Middle report among three ordered values.** The median treats tied values as
ordinary reports; in particular, a median at a closed interval endpoint stays inside.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Proposition 2.22, pp. 22–23; §2.3.1, Computational Problem 2.23, p. 24. Vadhan uses
majority for binary decisions. This order statistic lets the same three repetitions be tested at
two real cutoffs without converting the reports to one binary answer. -/
def middle (a b c : ℝ) := max (min a b) (min (max a b) c)

/-- **Exact outside probability of a median of three.** Take three
independent reports with the same finite real-valued law. For interval endpoints $l\le u$,
write $L,U$ for the single-report probabilities strictly below $l$ and strictly above $u$.
The median's outside probability is the sum of $3z^2-2z^3$ at these two masses. If both
are at most one half, the outside probability does not increase, with equality exactly
when each original tail is zero or one half. No symmetry, unbiasedness or absence of
atoms at the endpoints is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Proposition 2.22, pp. 22–23; §2.3.1, Computational Problem 2.23, p. 24. Vadhan proves
error reduction for Boolean majority. This result computes the total outside probability
exactly for three real reports; the interval may be asymmetric and the tightness statement is
proved here. -/
theorem outside {I : Type*} [Fintype I] (p x : I → ℝ) (nn : ∀ i, 0 ≤ p i)
    (norm : ∑ i, p i = 1) (l u : ℝ) (ord : l ≤ u) :
    let avg := fun f : I → ℝ ↦ ∑ i,p i*f i
    let L := avg fun i ↦ if x i<l then 1 else 0; let U := avg fun i ↦ if u<x i then 1 else 0
    let triple := avg fun i ↦ avg fun j ↦ avg fun k ↦
      if middle (x i) (x j) (x k)<l ∨ u<middle (x i) (x j) (x k) then 1 else 0
    let F := fun z : ℝ ↦ 3*z^2-2*z^3
    triple=F L+F U ∧ (L ≤ 1/2 → U ≤ 1/2 → triple ≤ L+U ∧
      (triple=L+U ↔ (L=0 ∨ L=1/2) ∧ (U=0 ∨ U=1/2))) := by
  classical
  intro avg L U triple F
  let maj := fun (a b c : ℝ) ↦ a*b+a*c+b*c-2*a*b*c
  have affine (v : I → ℝ) (a b : ℝ) : avg (fun i ↦ a+b*v i)=a+b*avg v := by
    dsimp [avg]; simp_rw [mul_add,sum_add_distrib,← sum_mul,norm,one_mul]
    have t i : p i*(b*v i)=b*(p i*v i) := by ring
    simp_rw [t,← mul_sum]
  have votes (v : I → ℝ) :
      avg (fun i ↦ avg fun j ↦ avg fun k ↦ maj (v i) (v j) (v k))=F (avg v) := by
    have linear a b z : maj a b z=a*b+(a+b-2*a*b)*z := by dsimp [maj]; ring
    simp_rw [linear,affine]
    have row a b : a*b+(a+b-2*a*b)*avg v=a*avg v+(a+avg v-2*a*avg v)*b := by ring
    simp_rw [row,affine]
    have col a : a*avg v+(a+avg v-2*a*avg v)*avg v=(avg v)^2+(2*avg v-2*(avg v)^2)*a := by ring
    simp_rw [col,affine]; dsimp [F]; ring
  let lo := fun z : ℝ ↦ if z<l then (1:ℝ) else 0; let hi := fun z : ℝ ↦ if u<z then (1:ℝ) else 0
  have cmp a b c : (if middle a b c<l ∨ u<middle a b c then (1:ℝ) else 0)=
      maj (lo a) (lo b) (lo c)+maj (hi a) (hi b) (hi c) := by
    dsimp [middle,lo,hi,maj]; simp only [max_lt_iff,min_lt_iff,lt_max_iff,lt_min_iff]
    split_ifs <;> norm_num <;> grind
  have add (a b : I → ℝ) : avg (fun i ↦ a i+b i)=avg a+avg b := by
    dsimp [avg]; simp_rw [mul_add,sum_add_distrib]
  have eq : triple=F L+F U := by dsimp only [triple]; simp_rw [cmp,add,votes]; rfl
  have nn' (z : ℝ → ℝ) (h : ∀ r, 0 ≤ z r) : 0 ≤ avg (fun i ↦ z (x i)) :=
    sum_nonneg (fun i _ ↦ mul_nonneg (nn i) (h _))
  have calcT z (h : 0≤z) (le : z ≤ 1/2) : 0 ≤ z-F z ∧ (z-F z=0 ↔ z=0 ∨ z=1/2) := by
    have e : z-F z=z*(1-z)*(1-2*z) := by dsimp [F]; ring
    rw [e]; constructor
    · exact mul_nonneg (mul_nonneg h (by linarith)) (by linarith)
    · simp only [mul_eq_zero]; constructor
      · rintro ((hz|hz)|hz) <;> first | exact Or.inl hz | right; linarith
      · rintro (rfl|rfl) <;> norm_num
  refine ⟨eq,?_⟩; intro hL hU
  have a := calcT L (nn' lo (fun z ↦ by dsimp [lo]; split <;> norm_num)) hL
  have b := calcT U (nn' hi (fun z ↦ by dsimp [hi]; split <;> norm_num)) hU
  refine ⟨by linarith [a.1,b.1],⟨?_,?_⟩⟩
  · intro z; exact ⟨a.2.mp (by linarith [a.1,b.1]),b.2.mp (by linarith [a.1,b.1])⟩
  · rintro ⟨ha,hb⟩; linarith [a.2.mpr ha,b.2.mpr hb]

end MathlibExt.Probability.MedianThreeTailTransfer
