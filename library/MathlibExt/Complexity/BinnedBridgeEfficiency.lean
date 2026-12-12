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

/-- **Exact efficiency cost of a binwise constant normalization bridge.**
Two positive laws have masses $p,q$ on the same finite cells, grouped in nonempty
bins. For sample sizes $m,n>0$ put $a=pq$, $d=q/m+p/n$. Normalize the bridge $h$ by
$\sum ah=1$. For independent samples of $m$ i.i.d. draws from $p$ and $n$ i.i.d. draws from $q$,
the second-moment term in the first-order (delta-method) relative variance of the ratio of
sample averages of $qh$ and $ph$ is $\sum ad h^2$; subtracting $1/m+1/n$ does not change
the optimum. For each bin let $A=\sum a$ and
$B=\sum ad$. The reciprocals of the unrestricted and binned optimal second moments
are $J=\sum a/d$ and $K=\sum A^2/B$. Their difference is an explicit within-bin
squared residual, zero exactly when $d$ is constant in every bin.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The exact
efficiency loss from requiring a two-sample normalization bridge to be constant within bins is
proved here. -/
theorem binned_bridge_efficiency {G I : Type*} [Fintype G] [Fintype I] [Nonempty G] [Nonempty I]
    (p q : G → I → ℝ) (hp : ∀ g i, 0 < p g i) (hq : ∀ g i, 0 < q g i)
    (m n : ℝ) (pm : 0 < m) (pn : 0 < n) :
    let a := fun g i => p g i*q g i; let d := fun g i => q g i/m+p g i/n
    let A := fun g => ∑ i,a g i; let B := fun g => ∑ i,a g i*d g i
    let J := ∑ g,∑ i,a g i/d g i; let K := ∑ g,(A g)^2/B g
    let M := fun h : G → I → ℝ => ∑ g,∑ i,a g i*h g i
    let R := fun h : G → I → ℝ => ∑ g,∑ i,a g i*d g i*(h g i)^2
    let fine := fun g i => (1/d g i)/J; let bin := fun g => (A g/B g)/K
    (M fine=1 ∧ R fine=1/J ∧ ∀ h,M h=1 → R fine≤R h) ∧
      (M (fun g _ => bin g)=1 ∧ R (fun g _ => bin g)=1/K ∧
        ∀ h : G → ℝ,M (fun g _ => h g)=1 → R (fun g _ => bin g)≤R (fun g _ => h g)) ∧
      J-K=(∑ g,∑ i,a g i*d g i*(1/d g i-A g/B g)^2) ∧
      (J=K ↔ ∀ g i j,d g i=d g j) := by
  intro a d A B J K M R fine bin
  have pa g i := mul_pos (hp g i) (hq g i)
  have pd g i : 0<d g i := add_pos (div_pos (hq g i) pm) (div_pos (hp g i) pn)
  have pab g : 0<A g := sum_pos (fun i _ => pa g i) univ_nonempty
  have pb g : 0<B g := sum_pos (fun i _ => mul_pos (pa g i) (pd g i)) univ_nonempty
  have pj : 0<J :=
    sum_pos (fun g _ => sum_pos (fun i _ => div_pos (pa g i) (pd g i)) univ_nonempty)
      univ_nonempty
  have pk : 0<K := sum_pos (fun g _ => div_pos (sq_pos_of_pos (pab g)) (pb g)) univ_nonempty
  have U g i : a g i*fine g i=(a g i/d g i)/J := by dsimp only [fine]; ring
  have mf : M fine=1 := by dsimp only [M]; simp_rw [U,←sum_div]; exact div_self pj.ne'
  have V g i : a g i*d g i*(fine g i)^2=(a g i*fine g i)/J := by
    dsimp only [fine]; field_simp [pj.ne',(pd g i).ne']
  have rf : R fine=1/J := by dsimp only [R]; simp_rw [V,←sum_div]; exact congrArg (·/J) mf
  have Mb (h : G → ℝ) : M (fun g _ => h g)=∑ g,A g*h g := by dsimp only [M,A]; simp_rw [←sum_mul]
  have Rb (h : G → ℝ) : R (fun g _ => h g)=∑ g,B g*(h g)^2 := by
    dsimp only [R,B]; simp_rw [←sum_mul]
  have mcell g : A g*bin g=((A g)^2/B g)/K := by dsimp only [bin]; ring
  have mb : M (fun g _ => bin g)=1 := by
    change M (fun g _ => bin g)=1; rw [Mb bin]; simp_rw [mcell,←sum_div]; exact div_self pk.ne'
  have rcell g : B g*(bin g)^2=A g*bin g/K := by dsimp only [bin]; field_simp [(pb g).ne',pk.ne']
  have rb : R (fun g _ => bin g)=1/K := by
    rw [Rb bin]; simp_rw [rcell,←sum_div]; rw [Mb bin] at mb; rw [mb]
  have line g i (t : ℝ) : a g i*d g i*(t-1/d g i)^2=
      a g i*d g i*t^2-2*a g i*t+a g i/d g i := by field_simp [(pd g i).ne']; ring
  have sub g : (∑ i,a g i/d g i)-(A g)^2/B g=∑ i,a g i*d g i*(1/d g i-A g/B g)^2 := by
    have vals i : a g i*d g i*(1/d g i-A g/B g)^2=
        a g i*d g i*(A g/B g)^2-a g i*(2*A g/B g)+a g i/d g i := by
      rw [show (1/d g i-A g/B g)^2=(A g/B g-1/d g i)^2 by ring,line]; ring
    simp_rw [vals,sum_add_distrib,sum_sub_distrib,←sum_mul]; change _=B g*_ - A g*_+_
    field_simp [(pb g).ne']; ring
  have gap : J-K=∑ g,∑ i,a g i*d g i*(1/d g i-A g/B g)^2 := by
    dsimp only [J,K]; rw [←sum_sub_distrib]; exact sum_congr rfl (fun g _ => sub g)
  refine ⟨⟨mf,rf,?_⟩,⟨mb,rb,?_⟩,gap,?_⟩
  · intro h mh; have term g i : 0≤a g i*d g i*(h g i)^2-(2/J)*(a g i*h g i)+(a g i/d g i)/J^2 := by
      have v := mul_nonneg (mul_pos (pa g i) (pd g i)).le (sq_nonneg (h g i-fine g i))
      convert v using 1; dsimp only [fine]; field_simp [(pd g i).ne',pj.ne']; ring
    have v := sum_nonneg (s := univ) (fun g _ => sum_nonneg (s := univ) (fun i _ => term g i))
    simp_rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_div] at v
    change 0≤R h-(2/J)*M h+J/J^2 at v; rw [mh] at v; rw [rf]
    field_simp [pj.ne'] at v ⊢; nlinarith only [v]
  · intro h mh; have term g : 0≤B g*(h g)^2-(2/K)*(A g*h g)+((A g)^2/B g)/K^2 := by
      have v := mul_nonneg (pb g).le (sq_nonneg (h g-bin g)); convert v using 1
      dsimp only [bin]; field_simp [(pb g).ne',pk.ne']; ring
    have v := sum_nonneg (s := univ) (fun g _ => term g); rw [Mb] at mh
    simp_rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_div,mh] at v
    change 0≤(∑ g,B g*(h g)^2)-2/K*1+K/K^2 at v; rw [rb,Rb]
    field_simp [pk.ne'] at v ⊢; nlinarith only [v]
  · constructor
    · intro same; have zero := gap; rw [same,sub_self] at zero
      have nn g i := mul_nonneg (mul_pos (pa g i) (pd g i)).le (sq_nonneg (1/d g i-A g/B g))
      have flat g i : 1/d g i=A g/B g := by
        have z := (sum_eq_zero_iff_of_nonneg (fun g _ => sum_nonneg (fun i _ => nn g i))).mp
          zero.symm g (mem_univ g)
        have zz := (sum_eq_zero_iff_of_nonneg (fun i _ => nn g i)).mp z i (mem_univ i)
        have h := (mul_eq_zero.mp zz).resolve_left (mul_pos (pa _ _) (pd _ _)).ne'
        exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp h)
      intro g i j; have v := (flat g i).trans (flat g j).symm; simpa using v
    · intro h; have flat g i : A g/B g=1/d g i := by
        have eq : B g=A g*d g i := by
          dsimp only [B,A]; rw [sum_mul]; exact sum_congr rfl (fun j _ => by rw [h g j i])
        rw [eq]; field_simp [(pab g).ne',(pd g i).ne']
      have t g i : 1/d g i-A g/B g=0 := sub_eq_zero.mpr (flat g i).symm
      simp_rw [t,zero_pow (by decide : 2≠0),mul_zero,sum_const_zero] at gap
      exact sub_eq_zero.mp gap

end MathlibExt.Probability
