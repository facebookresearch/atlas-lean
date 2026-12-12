/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Cropped mixed-pair histograms from finite tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan discusses uniform finite sources. The tilted matching-bin
ratios and identification under a cropped count origin are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CroppedMixedTicketPairRatios
open Polynomial

/-- **Ratio of adjacent tilted mixed-pair masses after suppressing the bin origin.**
A perfect matching on two colour classes of sizes $a,b$ can have $k≥0$ mixed pairs
exactly when $a-k$ and $b-k$ are nonnegative even integers. The number of such
matchings is $\binom ak\binom bk k!(a-k-1)!!(b-k-1)!!$, with $(-1)!!=1$.
When $k+2$ is feasible, it is the next bin. The ratio of its count to the count at
$k$ has factors $a-k,b-k$ above and $k+1,k+2$ below. A common
positive multiplier $g$ for each two-count increment permits exponential tilting.
The unknown first bin is $c$ and the reported index is $j$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan uses finite uniform supports. The cropped adjacent-ratio
readout for tilted matching counts is defined here. -/
noncomputable def ratio (a b c g j : ℝ) :=
  let k := c+2*j; g*(a-k)*(b-k)/((k+1)*(k+2))

/-- **Five cropped ratios identify the start bin, the tilt and the unordered populations.**
Assume nonnegative starting counts and positive tilts in both models. The six physical
bins are feasible when both colour counts have the proper parity and exceed the first
count by at least ten. The algebra allows real count parameters under the same size
bounds. Equality at the first five reported indices forces equal crop and tilt and
allows only a swap of the two hidden colour populations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan models equiprobable tickets on a finite support. The
five-ratio identification with unknown matching-bin origin is derived here. -/
theorem identify (a b c g A B C' G : ℝ) (start : 0 ≤ c ∧ 0 ≤ C')
    (room : c + 10 ≤ a ∧ c + 10 ≤ b ∧ C' + 10 ≤ A ∧ C' + 10 ≤ B) (tilt : 0 < g ∧ 0 < G) :
    (∀ j : Fin 5,ratio a b c g j=ratio A B C' G j) ↔
      c=C' ∧ g=G ∧ ((a=A ∧ b=B) ∨ (a=B ∧ b=A)) := by
  obtain ⟨sc,sC⟩ := start; obtain ⟨x,y,X,Y⟩ := room; obtain ⟨pg,pG⟩ := tilt
  let num := fun (a b c g : ℝ) ↦ C g*(C (a-c)-C 2*Polynomial.X)*(C (b-c)-C 2*Polynomial.X)
  let den := fun (c : ℝ) ↦ (C (c+1)+C 2*Polynomial.X)*(C (c+2)+C 2*Polynomial.X)
  constructor
  · intro h
    have eq : num a b c g*den C'=num A B C' G*den c := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun j : Fin 5 ↦ (j.val:ℝ))
      · intro i j e; change (i.val:ℝ)=(j.val:ℝ) at e; exact Fin.ext (by exact_mod_cast e)
      · intro j; have obs := h j; dsimp only [ratio] at obs
        have j0 : 0≤(j.val:ℝ) := Nat.cast_nonneg _
        have d : (c+2*j+1)*(c+2*j+2)≠0 := by positivity
        have D : (C'+2*j+1)*(C'+2*j+2)≠0 := by positivity
        have v := (div_eq_div_iff d D).mp obs
        simp [num,den]; linear_combination v
      · simp only [Fintype.card_fin]; apply Nat.lt_succ_of_le
        apply max_le <;> dsimp [num,den] <;> compute_degree
    have poly z := congrArg (eval z) eq
    simp only [num,den,eval_mul,eval_add,eval_sub,eval_C,eval_X] at poly
    have hidden k (p : k=1 ∨ k=2) : C'-c+(1-k)=0 ∨ C'-c+(2-k)=0 := by
      have v := poly (-(c+k)/2); have nz : g*(a+k)*(b+k)≠0 := by
        have pk : 0≤k := by rcases p with rfl|rfl <;> norm_num
        exact (mul_pos (mul_pos pg (by linarith)) (by linarith)).ne'
      have root : g*(a+k)*(b+k)*((C'-c+(1-k))*(C'-c+(2-k)))=0 := by
        rcases p with rfl|rfl <;> linear_combination v
      exact mul_eq_zero.mp ((mul_eq_zero.mp root).resolve_left nz)
    have h1 := hidden 1 (.inl rfl); have h2 := hidden 2 (.inr rfl)
    have crop : c=C' := by rcases h1 with h|h <;> rcases h2 with k|k <;> linarith
    subst C'
    have uncrop (j : ℝ) (pj : 0≤j) : g*(a-(c+2*j))*(b-(c+2*j))=G*(A-(c+2*j))*(B-(c+2*j)) := by
      apply mul_right_cancel₀ (show (c+2*j+1)*(c+2*j+2)≠0 by positivity); linear_combination poly j
    have u := uncrop 0 le_rfl; have v := uncrop 1 (by norm_num); have w := uncrop 2 (by norm_num)
    have gg : g=G := by linear_combination (u-2*v+w)/8
    subst G; have sum : a+b=A+B := by apply mul_left_cancel₀ pg.ne'; linear_combination (u-v)/2
    have prod : a*b=A*B := by apply mul_left_cancel₀ pg.ne'; linear_combination u+g*c*sum
    have root : (a-A)*(a-B)=0 := by linear_combination a*sum-prod
    rcases mul_eq_zero.mp root with k|k <;> first
      | exact ⟨rfl,rfl,.inl ⟨sub_eq_zero.mp k,by linarith only [sum,k]⟩⟩
      | exact ⟨rfl,rfl,.inr ⟨sub_eq_zero.mp k,by linarith only [sum,k]⟩⟩
  · rintro ⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ j <;> dsimp [ratio]; ring

end MathlibExt.InformationTheory.CroppedMixedTicketPairRatios
