/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Mean retry curves under tunable seed persistence

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided repetition, p. 19; §3.5.4, repeated tests, pp. 68–69. Vadhan uses independent
repetition and studies reuse of randomness. The partial-refresh waiting curve and its finite-grid
inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.RetryMeanPoleInventory
open Finset Polynomial
variable {I : Type*} [Fintype I]

/-- **Mean number of trials under probabilistic seed refresh after each miss.** The
parameter $z>1$ is reciprocal persistence. Draw the initial seed from $w$. Conditional
on the entire past and current seed $i$, each trial misses with probability $f_i$.
After each miss, independently keep the seed with probability $1/z$; otherwise redraw
independently from $w$. Put $H=\sum_i w_i/(z-f_i)$. The mean waiting time is
$H/(1-(z-1)H)$, including the successful trial. Nonnegative normalized weights
and physical miss probabilities
below one ensure a positive denominator.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided repetition, p. 19; §3.5.4, repeated tests, pp. 68–69. Vadhan discusses
independent repetition and randomness-efficient sampling. The partial-refresh mean is defined
here and validated by its renewal equations below. -/
noncomputable def mean (f w : I → ℝ) (z : ℝ) :=
  let H := ∑ i,w i/(z-f i); H/(1-(z-1)*H)

private theorem den (f w : I → ℝ) (lt : ∀ i, f i < 1) (nn : ∀ i, 0 ≤ w i)
    (norm : ∑ i, w i = 1) z (hz : 1 < z) : 0 < 1-(z-1)*∑ i,w i/(z-f i) := by
  nth_rw 1 [← norm]; rw [mul_sum,← sum_sub_distrib]
  have term i : w i-(z-1)*(w i/(z-f i))=w i*((1-f i)/(z-f i)) := by
    field_simp [show z-f i≠0 by have := lt i; linarith]; ring
  simp_rw [term]; have some : ∃ i,0 < w i := by
    by_contra! h
    have zero := sum_eq_zero (s := univ) (fun i _ ↦ le_antisymm (h i) (nn i)); linarith
  obtain ⟨i,hi⟩ := some; apply sum_pos'
  · intro j _
    exact mul_nonneg (nn j) (div_pos (sub_pos.mpr (lt j)) (sub_pos.mpr ((lt j).trans hz))).le
  exact ⟨i,mem_univ _,mul_pos hi (div_pos (sub_pos.mpr (lt i)) (sub_pos.mpr ((lt i).trans hz)))⟩

/-- **A finite set of mean waits identifies the seed weights at distinct miss rates.**
Consider two normalized nonnegative seed inventories on the same nonempty finite grid of
distinct rates below one; negative rates have only an algebraic interpretation.
The conditional mean satisfies the first-step balance with
persistence $1/z$ and a common restart mean. Equal means at as many distinct settings
above one as there are grid rates force all weights to agree. Repeated physical seed
rates can first be grouped by their common value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided repetition, p. 19; §3.5.4, repeated tests, pp. 68–69. Vadhan uses independent
trials and limited-independence repetition. The renewal verification and the finite calibration
at tunable refresh settings are proved here. -/
theorem identify [Nonempty I] (f w v : I → ℝ) (inj : Function.Injective f)
    (lt : ∀ i, f i < 1) (nn : ∀ i, 0 ≤ w i ∧ 0 ≤ v i) (wn : ∑ i, w i = 1) (vn : ∑ i, v i = 1)
    (z : I → ℝ) (sep : Function.Injective z) (hz : ∀ i, 1 < z i) :
    (∀ x : ℝ,1 < x → let M := mean f w x; let T := fun i ↦ (x+(x-1)*f i*M)/(x-f i)
      (∑ i,w i*T i)=M ∧ ∀ i,T i=1+f i*((1/x)*T i+(1-1/x)*M)) ∧
      ((∀ j,mean f w (z j)=mean f v (z j)) ↔ w=v) := by
  classical
  let H := fun p x ↦ ∑ i,(p : I → ℝ) i/(x-f i)
  refine ⟨?_,?_⟩
  · intro x px M T; have eq : M*(1-(x-1)*H w x)=H w x :=
      div_mul_cancel₀ _ (den f w lt (fun i ↦ (nn i).1) wn x px).ne'
    have t i : T i=(x+x*(x-1)*M)/(x-f i)-(x-1)*M := by
      dsimp only [T]; field_simp [show x-f i≠0 by have := lt i; linarith]; ring
    constructor
    · simp_rw [t,mul_sub]; rw [sum_sub_distrib,← sum_mul,wn,one_mul]
      have swap : (∑ i,w i*((x+x*(x-1)*M)/(x-f i)))=(x+x*(x-1)*M)*H w x := by
        dsimp only [H]; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      rw [← mul_sub x x 1,swap]; linear_combination -x*eq
    · intro i; dsimp only [T]
      field_simp [show x-f i≠0 by have := lt i; linarith,show x≠0 by linarith]; ring
  · constructor
    · intro obs; have comp j : H w (z j)=H v (z j) := by
        have eq := obs j; dsimp only [mean] at eq
        rw [div_eq_div_iff (den f w lt (fun i ↦ (nn i).1) wn _ (hz j)).ne'
          (den f v lt (fun i ↦ (nn i).2) vn _ (hz j)).ne'] at eq; dsimp [H]; linear_combination eq
      let L := fun i ↦ ∏ k ∈ univ.erase i,(X-C (f k))
      let P : ℝ[X] := ∑ i,C (w i-v i)*L i
      have eval x : P.eval x=∑ i,(w i-v i)*∏ k ∈ univ.erase i,(x-f k) := by
        simp [P,L,eval_finsetSum,eval_prod]
      have deg : P.natDegree < Fintype.card I := by
        have hi := Fintype.card_pos (α := I)
        apply lt_of_le_of_lt _ (show Fintype.card I-1 < Fintype.card I by omega)
        apply natDegree_sum_le_of_forall_le; intro i _; apply (natDegree_C_mul_le ..).trans
        apply (natDegree_prod_le ..).trans; simp [card_erase_of_mem]
      have zero : P=0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ sep (fun j ↦ by
        rw [eval]; have e : (∑ i,(w i-v i)/(z j-f i))=0 := by
          simp_rw [sub_div]; rw [sum_sub_distrib]; exact sub_eq_zero.mpr (comp j)
        have eq := congrArg (fun s : ℝ ↦ s*(∏ k : I,(z j-f k))) e
        rw [zero_mul,sum_mul] at eq
        convert eq using 1; apply sum_congr rfl; intro i _
        rw [← prod_erase_mul univ (fun k ↦ z j-f k) (mem_univ i)]
        field_simp [sub_ne_zero.mpr (ne_of_gt ((lt i).trans (hz j)))] ) deg
      funext i; have eq : P.eval (f i)=0 := by rw [zero,eval_zero]
      rw [eval,sum_eq_single i] at eq
      · apply sub_eq_zero.mp; apply (mul_eq_zero.mp eq).resolve_right
        apply prod_ne_zero_iff.mpr; intro k hk
        exact sub_ne_zero.mpr (fun same ↦ (mem_erase.mp hk).1 (inj same).symm)
      · intro j _ ne; have : i∈univ.erase j := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
        rw [prod_eq_zero this (sub_self _),mul_zero]
      · simp
    · rintro rfl _; rfl

end MathlibExt.Probability.RetryMeanPoleInventory
