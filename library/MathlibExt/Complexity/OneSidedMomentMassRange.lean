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
open Set Finset
open scoped BigOperators

/-- **A quadratic inequality exactly characterizes negative mass at fixed partial moments.**
Let $A,B>0$ be the negative and positive first partial moments, using magnitudes on
the negative side, and let $T$ be the raw second moment. Among finitely supported probability
laws with no atom at zero, the possible negative masses $p$ are precisely the interior
probabilities satisfying
$A^2(1-p)+B^2p\le T p(1-p)$. A law with at most two negative points and one positive
point realizes every permitted mass. Equality needs just one point on each side.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Section 11.5, p. 353, illustrates the absolute-value test function. The
sharp sign-mass region from first absolute and quadratic information is proved here. -/
theorem one_sided_moment_mass_range (A B T p : ℝ) (pa : 0 < A) (pb : 0 < B)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let fit := fun {n m : ℕ} (w x : Fin n → ℝ) (v y : Fin m → ℝ) =>
      (∀ i,0≤w i ∧ 0<x i) ∧ (∀ j,0≤v j ∧ 0<y j) ∧
      (∑ i,w i)=p ∧ (∑ j,v j)=1-p ∧ (∑ i,w i*x i)=A ∧ (∑ j,v j*y j)=B ∧
        (∑ i,w i*(x i)^2)+(∑ j,v j*(y j)^2)=T
    let ok := A^2*(1-p)+B^2*p≤T*p*(1-p)
    ((∃ (n m : ℕ) (w x : Fin n → ℝ) (v y : Fin m → ℝ),fit w x v y) ↔ ok) ∧
      (ok → ∃ (w x : Fin 2 → ℝ) (v y : Fin 1 → ℝ),fit w x v y) := by
  intro fit ok; let q := 1-p; have pq : 0<q := sub_pos.mpr hp.2
  let u := A/p; let v := B/q; have pu : 0<u := div_pos pa hp.1; have pv : 0<v := div_pos pb pq
  have eu : p*u=A := by dsimp only [u]; rw [mul_comm,div_mul_cancel₀ _ hp.1.ne']
  have ev : q*v=B := by dsimp only [v]; rw [mul_comm,div_mul_cancel₀ _ pq.ne']
  have test : ok ↔ p*u^2+q*v^2≤T := by
    dsimp only [ok]; change A^2*q+B^2*p≤T*p*q ↔ _
    rw [←eu,←ev]; constructor
    · intro h; apply (mul_le_mul_iff_left₀ (mul_pos hp.1 pq)).mp; nlinarith only [h]
    · intro h; nlinarith only [mul_le_mul_of_nonneg_right h (mul_pos hp.1 pq).le]
  have lower {n : ℕ} (w x : Fin n → ℝ) (nn : ∀ i,0≤w i) (t m : ℝ) (sw : ∑ i,w i=t)
      (sx : ∑ i,w i*x i=t*m) : t*m^2≤∑ i,w i*(x i)^2 := by
    have z := sum_nonneg (s := univ) (fun i _ => mul_nonneg (nn i) (sq_nonneg (x i-m)))
    have f i : w i*(x i-m)^2=w i*(x i)^2-2*m*(w i*x i)+w i*m^2 := by ring
    simp_rw [f] at z; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,sw,sx] at z
    linarith only [z]
  have construct (h : ok) : ∃ (w x : Fin 2 → ℝ) (v y : Fin 1 → ℝ),fit w x v y := by
    let d := u/2; let g := (T-(p*u^2+q*v^2))/(p*d); have pd : 0<d := half_pos pu
    have pg : 0≤g := div_nonneg (sub_nonneg.mpr (test.mp h)) (mul_pos hp.1 pd).le
    let t := g/(d+g); have sum := add_pos_of_pos_of_nonneg pd pg
    have eq : t*(d+g)=g := div_mul_cancel₀ _ sum.ne'
    have ett : g*(p*d)=T-(p*u^2+q*v^2) := div_mul_cancel₀ _ (mul_pos hp.1 pd).ne'
    have tg : 0≤t := div_nonneg pg sum.le
    have t1 : t≤1 := (div_le_one sum).mpr (by linarith only [pd])
    refine ⟨![p*t,p*(1-t)],![u-d,u+g],fun _ => q,fun _ => v,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i; fin_cases i
      · exact ⟨mul_nonneg hp.1.le tg,by change 0<u-u/2; linarith only [pu]⟩
      · exact ⟨mul_nonneg hp.1.le (sub_nonneg.mpr t1),add_pos_of_pos_of_nonneg pu pg⟩
    · exact fun _ => ⟨pq.le,pv⟩
    · simp [Fin.sum_univ_two]; ring
    · simp [q]
    · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
      linear_combination eu-p*eq
    · simpa only [Fin.sum_univ_one] using ev
    · simp only [Fin.sum_univ_two,Fin.sum_univ_one,Matrix.cons_val_zero,Matrix.cons_val_one]
      linear_combination ett+p*(d-g-2*u)*eq
  refine ⟨⟨?_,fun h => ?_⟩,construct⟩
  · rintro ⟨n,m,w,x,vv,y,nn,pp,sw,sv,sx,sy,se⟩
    have l := lower w x (fun i => (nn i).1) p u sw (sx.trans eu.symm)
    have r := lower vv y (fun i => (pp i).1) q v sv (sy.trans ev.symm)
    exact test.mpr (by linarith only [l,r,se])
  · obtain ⟨w,x,vv,y,f⟩ := construct h; exact ⟨2,1,w,x,vv,y,f⟩

end MathlibExt.Probability
