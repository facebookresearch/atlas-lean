/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Dispersion of one push per sender

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3 and random neighbor choices, p. 82. Vadhan defines vertex expansion and
considers independent neighbor choices in a random bipartite graph. The heterogeneous broadcast
calculation is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OnePushBroadcastDispersion
open Finset
variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

/-- **One-round independent sender mass.** For an assignment $x$ of one target to each sender,
`mass p x` is the product $\prod_i p_i(x_i)$. When each $p_i$ is nonnegative and sums to one, as
`misses` assumes, it is the probability of $x$ when the senders choose their targets independently,
sender $i$ according to $p_i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3 and random neighbor choices, p. 82. Vadhan considers random choices of
graph neighbors. This is the one-push model with arbitrary sender-specific probabilities. -/
noncomputable def mass (p : I → B → ℝ) (x : I → B) := ∏ i,p i (x i)

/-- **Pair covariance for missed targets in a single broadcast.** Under normalized
nonnegative sender laws, the probability that a target is missed is the product of the
senders' individual miss probabilities. Two distinct targets have nonpositive miss
covariance. It is strictly negative exactly
when neither target is surely hit and some sender has positive probability of hitting
each of them. For nonnegative target weights this gives an upper bound on the variance
of total missed weight by the sum of its individual variance terms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3 and random neighbor choices, p. 82. Vadhan defines vertex neighborhoods
and analyzes random neighbor choices. The covariance sign, strictness and dispersion bound here
are proved here. -/
theorem misses (p : I → B → ℝ) (nn : ∀ i b, 0 ≤ p i b) (one : ∀ i, (∑ b, p i b) = 1)
    (w : B → ℝ) (nw : ∀ b, 0 ≤ w b) :
    let E := fun f : (I → B) → ℝ ↦ ∑ x,mass p x*f x
    let z := fun (b : B) (x : I → B) ↦ if ∀ i,x i ≠ b then (1:ℝ) else 0
    let A := fun b ↦ ∏ i,(1-p i b)
    let C := fun a b ↦ E (fun x ↦ z a x*z b x)-A a*A b
    (∀ b,E (z b)=A b) ∧ (∀ a b,a ≠ b → C a b ≤ 0 ∧
      (C a b<0 ↔ (∀ i,p i a<1 ∧ p i b<1) ∧ ∃ i,0<p i a ∧ 0<p i b)) ∧
      E (fun x ↦ (∑ b,w b*z b x)^2)-(∑ b,w b*A b)^2 ≤ ∑ b,(w b)^2*A b*(1-A b) := by
  classical
  intro E z A C
  have avoid (S : Finset B) : E (fun x ↦ if ∀ i,x i ∉ S then 1 else 0)=∏ i,(1-∑ b ∈ S,p i b) := by
    let f := fun i b ↦ if b ∈ S then 0 else p i b
    have pt x : mass p x*(if ∀ i,x i ∉ S then 1 else 0)=∏ i,f i (x i) := by
      split_ifs with ok; · simp [mass,f,ok]
      push Not at ok; obtain ⟨i,h⟩ := ok; rw [mul_zero]; symm
      exact prod_eq_zero (mem_univ i) (ite_eq_left h)
    have row i : (∑ b,f i b)=1-∑ b ∈ S,p i b := by
      have part := sum_add_sum_compl S (p i); rw [one] at part
      have eq : (∑ b,f i b)=∑ b ∈ Sᶜ,p i b := by
        dsimp [f]; rw [sum_ite]; simp only [sum_const_zero,zero_add]
        congr 1; ext; simp
      linarith
    dsimp [E]; simp_rw [pt]; rw [← Fintype.prod_sum f]; simp_rw [row]
  have single b : E (z b)=A b := by simpa [z,A] using avoid {b}
  have neg a b (ne : a ≠ b) : C a b ≤ 0 ∧
      (C a b<0 ↔ (∀ i,p i a<1 ∧ p i b<1) ∧ ∃ i,0<p i a ∧ 0<p i b) := by
    let f := fun i ↦ 1-(p i a+p i b); let g := fun i ↦ (1-p i a)*(1-p i b)
    have law : E (fun x ↦ z a x*z b x)=∏ i,f i := by
      have expr x : z a x*z b x=(if ∀ i,x i ∉ ({a,b}:Finset B) then 1 else 0) := by
        dsimp [z]; simp only [mem_insert,mem_singleton,not_or,forall_and]; split_ifs <;> simp_all
      simp_rw [expr]; simpa [f,ne] using avoid {a,b}
    have prod : A a*A b=∏ i,g i := by dsimp [A,g]; rw [prod_mul_distrib]
    have sum i : p i a+p i b ≤ 1 := by
      have h := sum_le_univ_sum_of_nonneg (s := ({a,b}:Finset B)) (f := p i) (nn i)
      simpa [ne,one] using h
    have le i : f i ≤ g i := by dsimp [f,g]; nlinarith [mul_nonneg (nn i a) (nn i b)]
    have fn i : 0 ≤ f i := sub_nonneg.mpr (sum i)
    have gn i : 0 ≤ g i := (fn i).trans (le i)
    dsimp only [C]; rw [law,prod]
    have ord := prod_le_prod₀ (s := univ) (fun i _ ↦ fn i) (fun i _ ↦ le i)
    refine ⟨sub_nonpos.mpr ord,?_⟩; rw [sub_lt_zero]; constructor
    · intro lt; have pos := (prod_nonneg (s := univ) (fun i _ ↦ fn i)).trans_lt lt
      have gp i : 0<g i := lt_of_le_of_ne (gn i)
        (fun e ↦ pos.ne' (prod_eq_zero (mem_univ i) e.symm))
      refine ⟨?_,?_⟩
      · intro i; have h := gp i; dsimp [g] at h
        constructor <;> nlinarith [sum i,nn i a,nn i b,le i]
      · by_contra! no
        have eq i : f i=g i := by
          dsimp [f,g]; by_cases h : p i a=0
          · simp [h]
          · have b0 := no i (lt_of_le_of_ne (nn i a) (Ne.symm h))
            rw [le_antisymm b0 (nn i b)]; ring
        simp_rw [eq] at lt; exact lt_irrefl _ lt
    · rintro ⟨gp,i,pa,pb⟩
      have gi j : 0<g j := mul_pos (sub_pos.mpr (gp j).1) (sub_pos.mpr (gp j).2)
      have lt : f i<g i := by dsimp [f,g]; nlinarith [mul_pos pa pb]
      rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ _ (mem_univ i)]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (prod_le_prod₀ (fun j _ ↦ fn j) (fun j _ ↦ le j)) (fn i))
      exact (mul_lt_mul_of_pos_left lt (prod_pos (fun j _ ↦ gi j)))
  have pt x : (∑ b,w b*z b x)^2=∑ a,∑ b,w a*w b*(z a x*z b x) := by
    rw [sq,sum_mul]; apply sum_congr rfl; intro a _
    rw [mul_sum]; apply sum_congr rfl; intro b _; ring
  have raw : E (fun x ↦ (∑ b,w b*z b x)^2)=∑ a,∑ b,w a*w b*E (fun x ↦ z a x*z b x) := by
    dsimp only [E]; simp_rw [pt,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro a _
    rw [sum_comm]
    simp only [mul_left_comm (mass p _) (w a*w _) _,← mul_sum]
  have expand : (∑ b,w b*A b)^2=∑ a,∑ b,w a*w b*(A a*A b) := by
    rw [sq,sum_mul]; apply sum_congr rfl; intro a _
    rw [mul_sum]; apply sum_congr rfl; intro b _; ring
  refine ⟨single,neg,?_⟩; rw [raw,expand,← sum_sub_distrib]; apply sum_le_sum; intro a _
  rw [← sum_sub_distrib]; have bound b : w a*w b*E (fun x ↦ z a x*z b x)-w a*w b*(A a*A b) ≤
      if b=a then (w a)^2*A a*(1-A a) else 0 := by
    by_cases eq : a=b
    · subst b; simp only [ite_true]
      have zz x : z a x*z a x=z a x := by dsimp [z]; split_ifs <;> ring
      simp_rw [zz,single]; exact le_of_eq (by ring)
    · rw [ite_eq_right (Ne.symm eq),← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (nw _) (nw _)) (neg a b eq).1
  exact (sum_le_sum (fun b _ ↦ bound b)).trans_eq (by simp)

end MathlibExt.Combinatorics.OnePushBroadcastDispersion
