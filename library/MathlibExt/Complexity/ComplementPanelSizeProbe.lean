/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial Set
open scoped BigOperators

/-- **Two distinct random complements reveal the size of a hidden heterogeneous coin panel.**
Consider a panel of at least two mutually independent coins with pairwise distinct positive
odds across types. Choose a uniform singleton or a uniform pair of distinct coins independently
of outcomes. At positive arguments, divide perturbed count transforms by the unperturbed
transform. Complementing the chosen singleton yields the weighted mean of its factor
ratio. The whole one-complement response identifies type proportions but ignores a
common replication of the panel. A single two-distinct-complement response at argument
two fixes the replication scale whenever two different types occur. For a homogeneous
panel changing its multiplicity still has no effect on either experiment.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, defines independent product sampling. The
hidden-panel calibration from random complements is proved here. -/
theorem complement_panel_size_probe {I : Type*} [Fintype I] (r : I → ℝ)
    (pos : ∀ i, 0 < r i) (distinct : Function.Injective r) :
    let g := fun i t => (r i+t)/(1+r i*t)
    let n := fun p : I → ℕ => (∑ i,(p i:ℝ))
    let one := fun p t => (∑ i,(p i:ℝ)*g i t)/n p
    let two := fun p => ((∑ i,(p i:ℝ)*g i 2)^2-(∑ i,(p i:ℝ)*(g i 2)^2))/(n p*(n p-1))
    ∀ p q : I → ℕ,1<n p → 1<n q →
      (∀ t>0,one p t=one q t) → (∀ i,(p i:ℝ)/n p=(q i:ℝ)/n q) ∧
        (two p=two q ↔ p=q ∨ ∃ i,∀ j,j≠i → p j=0) := by
  classical
  intro g n one two p q pn qn same
  have P := zero_lt_one.trans pn; have Q := zero_lt_one.trans qn
  let u := fun i => (p i:ℝ)/n p; let v := fun i => (q i:ℝ)/n q
  have unit (k : I → ℕ) (pk : 0<n k) : ∑ i,(k i:ℝ)/n k=1 := by rw [←sum_div]; exact div_self pk.ne'
  let K : I → ℝ[X] := fun i => 1+C (r i)*X
  let poly := fun (u : I → ℝ) => ∑ i,C (u i)*(C (r i)+X)*∏ j∈univ.erase i,K j
  have mul (k : I → ℕ) (t : ℝ) (pt : 0<t) :
      (poly fun i => (k i:ℝ)/n k).eval t=one k t*∏ i,(1+r i*t) := by
    simp only [poly,K,eval_finsetSum,eval_mul,eval_C,eval_add,eval_X,eval_prod,eval_one]
    dsimp only [one,g]; rw [sum_div,sum_mul]; apply sum_congr rfl; intro i _
    rw [←mul_prod_erase univ (fun j => 1+r j*t) (mem_univ i)]
    have non : 1+r i*t≠0 := by have := pos i; positivity
    field_simp [non]
  have polys : poly u=poly v :=
    Polynomial.eq_of_infinite_eval_eq _ _ (Ioi_infinite (0:ℝ) |>.mono (by
      intro t pt; change (poly u).eval t=(poly v).eval t
      dsimp only [u,v]; rw [mul _ _ pt,mul _ _ pt,same t pt]))
  have nonfair i (nf : r i≠1) : u i=v i := by
    let t := -(1/r i)
    have root : (K i).eval t=0 := by
      dsimp only [K,t]; simp; field_simp [(pos i).ne']; ring
    have val (x : I → ℝ) : (poly x).eval t=x i*(r i+t)*∏ j∈univ.erase i,(K j).eval t := by
      simp only [poly,eval_finsetSum,eval_mul,eval_add,eval_C,eval_X,eval_prod]
      rw [sum_eq_single i (fun j _ ne => by
        rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩) root,mul_zero]) (by simp)]
    have nz : (∏ j∈univ.erase i,(K j).eval t)≠0 := by
      apply prod_ne_zero_iff.mpr; intro j hj; dsimp only [K,t]
      simp only [one_div,eval_add,eval_one,eval_mul,eval_C,eval_X,mul_neg,ne_eq]; intro eq
      apply distinct.ne (mem_erase.mp hj).1; field_simp [(pos i).ne'] at eq; linarith only [eq]
    have nr : r i+t≠0 := by
      intro e; dsimp only [t] at e; field_simp [(pos i).ne'] at e
      apply nf; nlinarith only [e,pos i,sq_nonneg (r i-1)]
    exact mul_right_cancel₀ nr (mul_right_cancel₀ nz (by rw [←val u,←val v,polys]))
  have uv i : u i=v i := by
    by_cases nf : r i=1
    · have rest : ∑ j∈univ.erase i,u j=∑ j∈univ.erase i,v j := by
        apply sum_congr rfl; intro j hj
        exact nonfair _ fun e => (mem_erase.mp hj).1 (distinct (e.trans nf.symm))
      have pu := sum_erase_add (univ : Finset I) u (mem_univ i)
      have qv := sum_erase_add (univ : Finset I) v (mem_univ i)
      change _+u i=∑ j,(p j:ℝ)/n p at pu; change _+v i=∑ j,(q j:ℝ)/n q at qv
      rw [unit p P,rest] at pu; rw [unit q Q] at qv; linarith only [pu,qv]
    · exact nonfair i nf
  let m := ∑ i,u i*g i 2; let s := ∑ i,u i*(g i 2)^2
  have form (k : I → ℕ) (hk : 1<n k) (prop : ∀ i,(k i:ℝ)/n k=u i) :
      two k=m^2-(s-m^2)/(n k-1) := by
    have coef i : (k i:ℝ)=n k*u i := by
      have h := (div_eq_iff (zero_lt_one.trans hk).ne').mp (prop i); linarith only [h]
    dsimp only [two,m,s]; simp_rw [coef,mul_assoc,←mul_sum]
    field_simp [(zero_lt_one.trans hk).ne',(sub_pos.mpr hk).ne']; ring
  have f := form p pn (fun _ => rfl); have h := form q qn (fun i => (uv i).symm)
  have var : ∑ i,u i*(g i 2-m)^2=s-m^2 := by
    have id i : u i*(g i 2-m)^2=u i*(g i 2)^2-2*m*(u i*g i 2)+m^2*u i := by ring
    simp_rw [id]; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,
      show ∑ i,u i=1 from unit p P]
    change s-2*m*m+_=s-m^2; ring
  have mass : ∃ i,p i≠0 := by by_contra! none; simp [n,none] at pn; linarith only [pn]
  obtain ⟨i,pi⟩ := mass
  have positive j (live : p j≠0) : 0<u j :=
    div_pos (by exact_mod_cast Nat.pos_of_ne_zero live) P
  have inject : Function.Injective (fun i => g i 2) := by
    intro j k eq; apply distinct; dsimp only [g] at eq
    have a := pos j; have b := pos k; field_simp at eq; linarith only [eq]
  refine ⟨uv,?_⟩; constructor
  · intro eq; rw [f,h] at eq; have factor : (s-m^2)*(n p-n q)=0 := by
      have same : (s-m^2)/(n p-1)=(s-m^2)/(n q-1) := by linarith only [eq]
      have cross := (div_eq_div_iff (sub_pos.mpr pn).ne' (sub_pos.mpr qn).ne').mp same
      linear_combination -cross
    rcases mul_eq_zero.mp factor with deg|count
    · right; refine ⟨i,?_⟩; intro j neq; by_contra live
      have fixed k (hk : p k≠0) : g k 2=m := by
        have le := single_le_sum (s := univ) (fun l _ =>
          mul_nonneg (show 0≤u l from div_nonneg (Nat.cast_nonneg (p l)) P.le)
            (sq_nonneg (g l 2-m))) (mem_univ k)
        rw [var,deg] at le
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
          (nonpos_of_mul_nonpos_right le (positive k hk)) (sq_nonneg _)))
      exact neq (inject ((fixed j live).trans (fixed i pi).symm))
    · left; funext j; have same := uv j; dsimp only [u,v] at same; rw [sub_eq_zero.mp count] at same
      exact_mod_cast (div_left_inj₀ Q.ne').mp same
  · rintro (rfl|⟨j,sole⟩)
    · rfl
    · have atj (F : I → ℝ) : (∑ k,u k*F k)=F j := by
        have uniq (k : I) (ne : k≠j) : u k=0 := by simp [u,sole k ne]
        have wgt : u j=1 := by
          have norm := unit p P; change ∑ k,u k=1 at norm
          rwa [sum_eq_single j (fun k _ ne => uniq k ne) (by simp)] at norm
        rw [sum_eq_single j (fun k _ ne => by rw [uniq k ne,zero_mul]) (by simp),wgt,one_mul]
      have deg : s=m^2 := by dsimp only [s,m]; rw [atj,atj]
      rw [f,h,deg]; ring

end MathlibExt.Probability
