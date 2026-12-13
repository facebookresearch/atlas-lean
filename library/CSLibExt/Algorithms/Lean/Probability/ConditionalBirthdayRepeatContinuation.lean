/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Anonymous birthday readings from two separately conditioned populations -/

@[expose] public section
namespace RepeatScale
open Multiset Polynomial

/-- **Measure the distinct-draw survival curve only after the first two draws disagree.**
A finite multiset gives the masses of the labels, including zero masses. For
k independent draws, each selection of k different labels contributes the
product of their masses in every ordering. Divide this survival probability
by the two-draw survival probability. At k at least two this is a conditional
probability whenever the masses sum to one and two different labels have
positive mass. The displayed formula is defined on arbitrary real inputs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies independent random
choices. The censored survival register is local. Defined here. -/
noncomputable def later (s : Multiset ℝ) (k : ℕ) :=
  k.factorial * s.esymm k / (2*s.esymm 2)

/-- **Measure continuation of an initial repeated label without naming the label.**
Draw three iid labels from the same finite probability table. Condition on the first two
labels coinciding and report whether the third equals them. This continuation probability
is the sum of cubed masses divided by the sum of squared masses. The cohort's
frequency and the identity of the repeated label are not supplied.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent random
choices. The continuation reading is local. Defined here. -/
noncomputable def again (s : Multiset ℝ) := (s.map (· ^ 3)).sum / (s.map (· ^ 2)).sum

private theorem insertNext (s : Multiset ℝ) (x : ℝ) (k : ℕ) :
    (x ::ₘ s).esymm (k+1)=s.esymm (k+1)+x*s.esymm k := by
  simp [Multiset.esymm,Multiset.powersetCard_cons,Multiset.map_map,
    Multiset.sum_map_mul_left]

private theorem moments (s : Multiset ℝ) : s.esymm 1=s.sum ∧
    2*s.esymm 2=s.sum^2-(s.map (·^2)).sum ∧
    6*s.esymm 3=s.sum^3-3*s.sum*(s.map (·^2)).sum+2*(s.map (·^3)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm_of_card_lt (s:=(0:Multiset ℝ)) (n:=1) (by decide),
      Multiset.esymm_of_card_lt (s:=(0:Multiset ℝ)) (n:=2) (by decide),
      Multiset.esymm_of_card_lt (s:=(0:Multiset ℝ)) (n:=3) (by decide)]
  | cons x s ih =>
    obtain ⟨a,b,c⟩:=ih
    rw [insertNext s x 0,insertNext s x 1,insertNext s x 2]
    simp only [Multiset.esymm_zero,mul_one,Multiset.sum_cons,Multiset.map_cons]
    refine ⟨by linarith,?_,?_⟩
    · linear_combination b+2*x*a
    · linear_combination c+3*x*b

private theorem live (s : Multiset ℝ) (sum : s.sum = 1) (pos : ∀ x ∈ s, 0 ≤ x)
    (nontriv : ∀ x ∈ s, x < 1) :
    0<(s.map (·^2)).sum ∧ (s.map (·^2)).sum<1 ∧ (s.map (·^3)).sum<(s.map (·^2)).sum := by
  classical
  obtain ⟨x,m,xp⟩ : ∃ x ∈ s,0<x := by
    by_contra! bad; have z : s.sum=0 := Multiset.sum_eq_zero
      (fun x m => (bad _ m).antisymm (pos _ m)); linarith
  have strict (f g : ℝ → ℝ) (h : ∀ v ∈ s,f v≤g v) (atX : f x<g x) :
      (s.map f).sum<(s.map g).sum := by
    rw [←Multiset.cons_erase m,Multiset.map_cons,Multiset.map_cons,
      Multiset.sum_cons,Multiset.sum_cons]
    exact add_lt_add_of_lt_of_le atX
      (Multiset.sum_map_le_sum_map f g (fun v vm => h v (Multiset.mem_of_mem_erase vm)))
  have ap:=nontriv x m
  have one:=strict (fun _ => 0) (·^2) (fun v _ => sq_nonneg v) (sq_pos_of_pos xp)
  have two:=strict (·^2) id (fun v vm => by
    dsimp; nlinarith [mul_nonneg (pos v vm) (sub_nonneg.mpr (nontriv v vm).le)])
    (by dsimp; nlinarith [mul_pos xp (sub_pos.mpr ap)])
  have three:=strict (·^3) (·^2) (fun v vm => by
    nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr (nontriv v vm).le)])
    (by nlinarith [mul_pos (sq_pos_of_pos xp) (sub_pos.mpr ap)])
  exact ⟨by simpa using one,by simpa [sum] using two,three⟩

/-- **Two conditional third-draw reports recover the erased initial collision frequency.**
Labels are independent draws from one finite real probability table. Zero
masses are allowed; the total mass is one and every mass is nonnegative and
strictly below one, so both initial cohorts occur. Write a for the probability
of three different labels given two different labels and b for the third
repeating the first given an initial repeat. The missing frequency of an
initial repeat equals (1 minus a) divided by (3 minus a minus twice b), with
strictly positive denominator. This uses no later draw or named report.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies random draws. The
two-cohort calibration is local. Proved here. -/
theorem calibrate (s : Multiset ℝ) (sum : s.sum = 1) (pos : ∀ x ∈ s, 0 ≤ x)
    (nontriv : ∀ x ∈ s, x < 1) :
    let a := later s 3
    let b := again s
    0 < 3-a-2*b ∧ (s.map (·^2)).sum=(1-a)/(3-a-2*b) := by
  intro a b
  obtain ⟨cp,lt,sm⟩:=live s sum pos nontriv
  obtain ⟨_,quad,cube⟩:=moments s; rw [sum] at quad cube
  let c:=(s.map (·^2)).sum; let t:=(s.map (·^3)).sum
  change 2*s.esymm 2=1^2-c at quad; change 6*s.esymm 3=1^3-3*1*c+2*t at cube
  have A : a*(1-c)=1-3*c+2*t := by
    change (↑(Nat.factorial 3)*s.esymm 3/(2*s.esymm 2))*(1-c)=_
    rw [show 1-c=2*s.esymm 2 by linarith]; rw [div_mul_cancel₀ _ (by dsimp [c] at *; linarith)]
    norm_num [Nat.factorial] at *; linarith
  have B : b*c=t := div_mul_cancel₀ _ cp.ne'
  have strict : a<1 := by
    by_contra! ge; have h:=mul_le_mul_of_nonneg_right ge (show 0≤1-c by dsimp [c]; linarith)
    dsimp [c,t] at *; linarith
  have bt : b<1 := (div_lt_one cp).mpr sm
  have denom : 0<3-a-2*b := by linarith
  refine ⟨denom,(eq_div_iff denom.ne').mpr ?_⟩; change c*(3-a-2*b)=1-a
  linear_combination A-2*B

/-- **Conditional later survival and one repeat-continuation rate identify all bucket masses.**
The two possible iid label laws have the same finite alphabet size and
nonnegative real masses summing to one. Each mass is strictly below one in
both laws, so neither initial cohort is impossible. Compare later survival
conditioned on the first two being different at each length from three up
to the alphabet size, and compare the conditional third-draw continuation
after an initial repeat. These readings agree exactly when the multisets of
masses agree, including repeated and zero masses. When there are just two
labels, the three-different probability is known to be zero without a report.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies independent trials.
The censored mass reconstruction is local. Proved here. -/
theorem identify (s t : Multiset ℝ) (size : s.card = t.card) (ss : s.sum = 1) (ts : t.sum = 1)
    (sp : ∀ x ∈ s, 0 ≤ x ∧ x < 1) (tp : ∀ x ∈ t, 0 ≤ x ∧ x < 1) :
    ((∀ k, 3≤k → k≤s.card → later s k=later t k) ∧ again s=again t) ↔ s=t := by
  constructor
  · rintro ⟨obs,b⟩; have three : later s 3=later t 3 := by
      by_cases small : s.card<3
      · simp [later,Multiset.esymm_of_card_lt small,Multiset.esymm_of_card_lt (size ▸ small)]
      · exact obs 3 le_rfl (by omega)
    have cs:=(calibrate s ss (fun x m => (sp x m).1) (fun x m => (sp x m).2)).2
    have ct:=(calibrate t ts (fun x m => (tp x m).1) (fun x m => (tp x m).2)).2
    rw [three,b] at cs; have eq:=cs.trans ct.symm
    obtain ⟨one,quad,_⟩:=moments s; obtain ⟨one',quad',_⟩:=moments t
    have two : s.esymm 2=t.esymm 2 := by rw [ss] at quad; rw [ts] at quad'; linarith
    have lt:=(live s ss (fun x m => (sp x m).1) (fun x m => (sp x m).2)).2.1
    have nz : 2*s.esymm 2≠0 := by rw [ss] at quad; linarith
    have all k (room : k≤s.card) : s.esymm k=t.esymm k := by
      rcases k with _|_|_|k
      · simp
      · rw [one,one',ss,ts]
      · exact two
      · have q:=obs _ (by omega) room; dsimp [later] at q; rw [←two] at q
        exact (mul_left_cancel₀ (by positivity : (↑(Nat.factorial (k+3)):ℝ)≠0))
          ((div_left_inj₀ nz).mp q)
    let P:=fun l : Multiset ℝ => (l.map (fun x => X-C x)).prod
    have polys : P s=P t := by
      ext k; by_cases h : k≤s.card
      · dsimp [P]
        rw [s.prod_X_sub_C_coeff h,t.prod_X_sub_C_coeff (size ▸ h),←size,all _ (by omega)]
      · have out l (m : l.card<k) : (P l).coeff k=0 := by
          apply coeff_eq_zero_of_natDegree_lt; simpa [P] using m
        rw [out s (by omega),out t (by omega)]
    have h:=congrArg Polynomial.roots polys; simpa [P] using h
  · rintro rfl; simp

end RepeatScale
