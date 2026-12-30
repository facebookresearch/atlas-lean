/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset

-- Motivation (not part of the statement): for a job with one geometric miss rate $q$, the
-- probability that the number of misses before success is divisible by two is $x=1/(1+q)$, and
-- by three is $F(x)$ below. Nothing in this file proves these two readings; the theorem is about
-- the function $F$ only.
/-- **A sharp boundary for matching both means of $x$ and $F(x)=x^2/(1-x+x^2)$ on $[g,1]$.**
Let $1/2<g<m<1$, let $F(x)=x^2/(1-x+x^2)$, and put $(1-g)m^2+2gm$ for the phase and
$z=(1-gm)/(g+(1-g)m)$.

The phase is at least $1$ (equality included) if and only if the following holds: for every
finite index type $I$, positive weights $w_i$ with $\sum_i w_i=1$ and points $x_i\in[g,1]$
with $\sum_i w_ix_i=m$ and $\sum_i w_iF(x_i)=F(m)$, every $x_i$ equals $m$.

If the phase is less than $1$, then $m<z<1$, and for every $y$ with $m<y<1$ and every real
$t$: we have $0<t<1$, $(1-t)g+ty=m$ and $(1-t)F(g)+tF(y)=F(m)$ if and only if $y=z$ and
$t=(m-g)/(z-g)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, for product distributions of finitely many
independent coordinates, the setting of the counter model that motivates $F$; that model is not
formalized here. The boundary and the two-point solution are proved here. -/
theorem wrapped_counter_rigidity_boundary (g m : ℝ) (lo : 1 / 2 < g) (gm : g < m) (top : m < 1) :
    let D := fun x : ℝ => 1-x+x^2; let F := fun x => x^2/D x
    let phase := (1-g)*m^2+2*g*m
    let z := (1-g*m)/(g+(1-g)*m)
    (1≤phase ↔ ∀ {I : Type} [Fintype I] (w x : I → ℝ),
      (∀ i,0<w i ∧ x i∈Icc g 1) → (∑ i,w i)=1 → (∑ i,w i*x i)=m →
      (∑ i,w i*F (x i))=F m → ∀ i,x i=m) ∧
      (phase<1 → z∈Ioo m 1 ∧ ∀ y∈Ioo m 1,∀ t : ℝ,
        (t∈Ioo (0:ℝ) 1 ∧ (1-t)*g+t*y=m ∧ (1-t)*F g+t*F y=F m) ↔
          y=z ∧ t=(m-g)/(z-g)) := by
  classical
  intro D F phase z
  have pd (x : ℝ) : 0<D x := by dsimp [D]; nlinarith only [sq_nonneg (x-1/2)]
  have pg : 0<g := by linarith
  have pm := pg.trans gm
  have ug := gm.trans top
  have coeff : 0<g+(1-g)*m := add_pos pg (mul_pos (sub_pos.mpr ug) pm)
  have zid : z*(g+(1-g)*m)=1-g*m := div_mul_cancel₀ _ coeff.ne'
  have blind (h : phase<1) : z∈Ioo m 1 := by
    constructor
    · apply (lt_div_iff₀ coeff).mpr; dsimp only [phase] at h; nlinarith only [h]
    · apply (div_lt_one coeff).mpr; linarith only [lo,gm]
  have chord y t (my : m<y) (mean : (1-t)*g+t*y=m) :
      ((1-t)*F g+t*F y=F m ↔ y=z) := by
    have tw : t=(m-g)/(y-g) := (eq_div_iff (sub_pos.mpr (gm.trans my)).ne').mpr
      (by linarith only [mean])
    rw [tw]; let C := D g*D y*D m
    have cp : C≠0 := (mul_pos (mul_pos (pd g) (pd y)) (pd m)).ne'
    have eq : ((1-(m-g)/(y-g))*F g+((m-g)/(y-g))*F y-F m)*C=
        (m-g)*(y-m)*(1-g*m-y*(g+(1-g)*m)) := by
      dsimp only [C,F]
      field_simp [(pd g).ne',(pd y).ne',(pd m).ne',(sub_pos.mpr (gm.trans my)).ne']
      dsimp only [D]; ring
    have pp := mul_pos (sub_pos.mpr gm) (sub_pos.mpr my)
    constructor
    · intro h; rw [h,sub_self,zero_mul] at eq
      have e := (mul_eq_zero.mp eq.symm).resolve_left pp.ne'; apply (eq_div_iff coeff.ne').mpr
      linarith only [e]
    · intro e; have zz : 1-g*m-y*(g+(1-g)*m)=0 := by rw [e,zid,sub_self]
      rw [zz,mul_zero] at eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right cp)
  have alt (h : phase<1) : let t := (m-g)/(z-g); t∈Ioo (0:ℝ) 1 ∧
      (1-t)*g+t*z=m ∧ (1-t)*F g+t*F z=F m := by
    intro t; have mz := (blind h).1; have pos := sub_pos.mpr (gm.trans mz)
    have mean : (1-t)*g+t*z=m := by dsimp only [t]; field_simp; ring
    exact ⟨⟨div_pos (sub_pos.mpr gm) pos,(div_lt_one pos).mpr (by linarith)⟩,mean,
      (chord z t mz mean).mpr rfl⟩
  constructor
  · constructor
    · intro h I inst w x box total mean report
      let slope := m*(2-m)/(D m)^2
      let E := fun y => F m+slope*(y-m)-F y
      have f y : E y*((D m)^2*D y)=(y-m)^2*((m*(2-m))*y+m^2-1) := by
        dsimp only [E,slope,F]; field_simp [(pd y).ne',(pd m).ne']; dsimp only [D]; ring
      have mp := mul_pos pm (show 0<2-m by linarith)
      have base : 0≤m*(2-m)*g+m^2-1 := by dsimp only [phase] at h; linarith only [h]
      have non y (gy : g≤y) : 0≤E y := by
        apply nonneg_of_mul_nonneg_left (b := (D m)^2*D y) _ (mul_pos (sq_pos_of_pos (pd m)) (pd y))
        rw [f]; apply mul_nonneg (sq_nonneg _)
        nlinarith only [base,mul_nonneg mp.le (sub_nonneg.mpr gy)]
      have strict y (my : m<y) : 0<E y := by
        apply pos_of_mul_pos_left (b := (D m)^2*D y) _ (mul_pos (sq_pos_of_pos (pd m)) (pd y)).le
        rw [f]; apply mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr my.ne')); nlinarith only [base,
          mul_pos mp (sub_pos.mpr (gm.trans my))]
      have zero : (∑ i,w i*E (x i))=0 := by
        have each i : w i*E (x i)=w i*(F m-slope*m)+slope*(w i*x i)-w i*F (x i) := by
          dsimp only [E]; ring
        simp_rw [each]
        rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,total,mean,report]; ring
      have le i : x i≤m := by
        by_contra! my; have t0 := single_le_sum (s:=univ) (fun j _ => mul_nonneg (box j).1.le
          (non _ (box j).2.1)) (mem_univ i)
        rw [zero] at t0; exact (mul_pos (box i).1 (strict _ my)).not_ge t0
      have all : (∑ i,w i*(m-x i))=0 := by
        simp_rw [mul_sub]; rw [sum_sub_distrib,←sum_mul,total,mean]; ring
      intro i; apply le_antisymm (le i); by_contra! low
      have z0 := single_le_sum (s:=univ) (fun j _ =>
        mul_nonneg (box j).1.le (sub_nonneg.mpr (le j)))
        (mem_univ i)
      rw [all] at z0; exact (mul_pos (box i).1 (sub_pos.mpr low)).not_ge z0
    · intro rigid; by_contra! low
      let t := (m-g)/(z-g); have a := alt low; have hz := blind low
      let w : Fin 2 → ℝ := ![1-t,t]; let x : Fin 2 → ℝ := ![g,z]
      have box : ∀ i,0<w i ∧ x i∈Icc g 1 := by
        intro i; fin_cases i
        · exact ⟨sub_pos.mpr a.1.2,le_rfl,ug.le⟩
        · exact ⟨a.1.1,(gm.trans hz.1).le,hz.2.le⟩
      have norm : (∑ i,w i)=1 := by simp [w,Fin.sum_univ_two]
      have m1 : (∑ i,w i*x i)=m := by simpa [w,x,Fin.sum_univ_two] using a.2.1
      have m2 : (∑ i,w i*F (x i))=F m := by simpa [w,x,Fin.sum_univ_two] using a.2.2
      exact gm.ne (rigid w x box norm m1 m2 0)
  · intro low; refine ⟨blind low,?_⟩; intro y hy t
    constructor
    · rintro ⟨_,mean,both⟩; have e := (chord y t hy.1 mean).mp both; subst y
      refine ⟨rfl,(eq_div_iff (sub_pos.mpr (gm.trans hy.1)).ne').mpr ?_⟩; linarith only [mean]
    · rintro ⟨rfl,rfl⟩; exact alt low

end MathlibExt.Probability
