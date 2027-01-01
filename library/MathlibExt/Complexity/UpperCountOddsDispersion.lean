/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Dispersion of heterogeneous failure odds from the top three count probabilities.**
At least three independent coins have success probabilities in $(0,1)$. Independently of all
coin outcomes, activate the panel with fixed probability $g\in(0,1]$; report the success
count if active and zero otherwise.
Write $A,B,C$ for the probabilities of reporting all successes, one short, and two short.
For $n$ coins the individual failure odds have mean $m=B/(nA)$ and population variance
$v=(n-1)m^2-2C/(nA)$. Thus $v=0$ precisely for a homogeneous panel, in which case the
common success chance is $1/(1+m)$ and the activity probability is $A(1+m)^n$.
For heterogeneous panels each squared odds deviation is at most $nv$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, introduces independent bits with individual
biases. The three-mass dispersion diagnostic with a shared dropout is proved here. -/
theorem upper_count_odds_dispersion {I : Type*} [Fintype I] [DecidableEq I]
    (size : 3 ≤ Fintype.card I) (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (g : ℝ) (hg : g ∈ Set.Ioc 0 1) :
    let n := (Fintype.card I:ℝ)
    let mass := fun (S : Finset I) => g*∏ i,if i∈S then 1-p i else p i
    let A := mass ∅
    let B := ∑ i,mass {i}
    let C := (∑ i,∑ j∈univ.erase i,mass {i,j})/2
    let m := B/(n*A)
    let v := (n-1)*m^2-2*C/(n*A)
    let r := fun i => (1-p i)/p i
    0<A ∧ (∑ i,r i)=n*m ∧ (∑ i,(r i-m)^2)=n*v ∧
      (∀ i,(r i-m)^2≤n*v) ∧ (v=0 ↔ ∀ i,p i=1/(1+m)) ∧
      (v=0 → g=A*(1+m)^(Fintype.card I)) := by
  classical
  intro n mass A B C m v r
  have posA : 0<A := by
    dsimp only [A,mass]; simp only [notMem_empty,ite_false]
    exact mul_pos hg.1 (prod_pos (fun i _ => (hp i).1))
  have nt : 0<n := by change 0<(Fintype.card I:ℝ); exact_mod_cast (show 0<Fintype.card I by omega)
  have rm i : p i*r i=1-p i := by dsimp only [r]; field_simp [(hp i).1.ne']
  have fac S : mass S=A*∏ i∈S,r i := by
    have each i : (if i∈S then 1-p i else p i)=p i*(if i∈S then r i else 1) := by
      split_ifs <;> simp [rm]
    dsimp only [mass,A]; simp only [notMem_empty,ite_false]; simp_rw [each,prod_mul_distrib]
    rw [prod_ite]; simp [mul_assoc]
  have one : B=A*(∑ i,r i) := by dsimp only [B]; simp_rw [fac,prod_singleton,←mul_sum]
  have two : 2*C=A*((∑ i,r i)^2-∑ i,(r i)^2) := by
    have row i : (∑ j∈univ.erase i,mass {i,j})=A*(r i*((∑ j,r j)-r i)) := by
      have e := sum_erase_add univ r (mem_univ i)
      have er : (∑ j,r j)-r i=∑ j∈univ.erase i,r j := by linarith only [e]
      rw [er,←mul_assoc,mul_sum]; apply sum_congr rfl; intro j hj
      rw [fac,prod_insert (by simpa using (ne_of_mem_erase hj).symm),prod_singleton]; ring
    dsimp only [C]; rw [sum_congr rfl (fun i _ => row i),←mul_sum]
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul]
    ring
  have sm : (∑ i,r i)=n*m := by dsimp only [m]; rw [one]; field_simp [nt.ne',posA.ne']
  have sq : (∑ i,(r i-m)^2)=n*v := by
    have e i : (r i-m)^2=(r i)^2-2*m*r i+m^2 := by ring
    simp_rw [e,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,sm]
    change _=n*((n-1)*m^2-2*C/(n*A)); field_simp [nt.ne',posA.ne']
    rw [sm] at two; nlinarith only [two]
  have le i : (r i-m)^2≤n*v := sq ▸ single_le_sum (fun i _ => sq_nonneg (r i-m)) (mem_univ i)
  have fit i : r i=m ↔ p i=1/(1+m) := by
    constructor
    · intro h; have e := rm i; rw [h] at e
      have pm : 0<1+m := by rw [←h]; linarith only [div_pos (sub_pos.mpr (hp i).2) (hp i).1]
      apply (eq_div_iff pm.ne').mpr; linarith only [e]
    · intro h; have non : 1+m≠0 := by intro e; rw [e,div_zero] at h; linarith only [h,(hp i).1]
      have e := (eq_div_iff non).mp h; apply mul_left_cancel₀ (hp i).1.ne'; linarith only [e,rm i]
  have iff' : v=0 ↔ ∀ i,p i=1/(1+m) := by
    constructor
    · intro z i; apply (fit i).mp; have l := le i; rw [z,mul_zero] at l
      nlinarith only [l,sq_nonneg (r i-m)]
    · intro h; have all i := (fit i).mpr (h i)
      simp_rw [all,sub_self,zero_pow (by decide : 2≠0),sum_const_zero] at sq
      exact (mul_eq_zero.mp sq.symm).resolve_left nt.ne'
  refine ⟨posA,sm,sq,le,iff',?_⟩
  intro z; have h := iff'.mp z; have i : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have pm : 1+m≠0 := by
    intro e; have a := h (Classical.choice i); rw [e,div_zero] at a
    linarith only [a,(hp (Classical.choice i)).1]
  dsimp only [A,mass]; simp only [notMem_empty,ite_false]; simp_rw [h]; simp [pm]

end MathlibExt.Probability
