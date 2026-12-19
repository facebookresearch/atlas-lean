/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **The minimum case-mix imbalance that can erase a positive adjusted contrast.**
Use strata of positive reference masses $w_i$ summing to $1$ and treatment fraction $t$. Relative
arm weights
are $1+(1-t)d_i$ and $1-td_i$, with weighted mean shift zero. Let $G>0$ be the reference
contrast and $h_i=(1-t)y_i+t z_i$ the blended outcome. If $h$ has variance $V>0$, every
nonpositive crude contrast costs at least $G^2/V$ in mean squared relative imbalance.
Equality requires exact cancellation and a unique shift vector. The bound is attained by
valid arm weights precisely when that vector keeps both arms nonnegative in every stratum.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear regression).
Proved here: the sharp cost and attainability criterion for reversal under fixed pooled weights.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem case_mix_reversal_energy {ι : Type*} [Fintype ι] (w y z : ι → ℝ) (t : ℝ)
    (wp : ∀ i, 0 < w i) (wn : ∑ i, w i = 1) :
    let E := fun f : ι → ℝ => ∑ i,w i*f i
    let G := E (fun i => y i-z i); let h := fun i => (1-t)*y i+t*z i
    let H := fun i => h i-E h; let V := E (fun i => H i^2)
    let C := fun d : ι → ℝ => E (fun i => (1+(1-t)*d i)*y i-(1-t*d i)*z i)
    let Q := fun d : ι → ℝ => E (fun i => d i^2); let best := fun i => -G/V*H i
    let ok := fun d : ι → ℝ => ∀ i,0≤1+(1-t)*d i ∧ 0≤1-t*d i
    0<G → 0<V → E best=0 ∧ C best=0 ∧ Q best=G^2/V ∧
      (∀ d,E d=0 → C d≤0 → G^2/V≤Q d ∧ (G^2/V=Q d ↔ d=best)) ∧
      ((∃ d,ok d ∧ E d=0 ∧ C d≤0 ∧ Q d=G^2/V) ↔ ok best) := by
  intro E G h H V C Q best ok gp vp
  have lin (a : ℝ) (f g : ι → ℝ) : E (fun i => f i+a*g i)=E f+a*E g := by
    dsimp only [E]; rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  have hom (a : ℝ) (f : ι → ℝ) : E (fun i => a*f i)=a*E f := by
    dsimp only [E]; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have cen : E H=0 := by
    dsimp only [E,H]; simp_rw [mul_sub]; rw [sum_sub_distrib,←sum_mul,wn,one_mul,sub_self]
  have mean : E best=0 := by dsimp only [best]; rw [hom,cen,mul_zero]
  have cross d (md : E d=0) : C d=G+E (fun i => d i*H i) := by
    dsimp only [C,G]
    have pt i : (1+(1-t)*d i)*y i-(1-t*d i)*z i=
        ((y i-z i)+1*(d i*H i))+(E h)*d i := by dsimp only [H,h]; ring
    simp_rw [pt]; rw [lin,lin,md]; ring
  have cb : C best=0 := by
    rw [cross _ mean]; dsimp only [best]; simp_rw [show ∀ i,-G/V*H i*H i=(-G/V)*H i^2 by
      intro i; ring,hom]; change G+(-G/V)*V=0; field_simp; ring
  have qb : Q best=G^2/V := by
    dsimp only [Q,best]; simp_rw [mul_pow,hom]; change (-G/V)^2*V=G^2/V; field_simp
  have bound d (md : E d=0) (cd : C d≤0) : G^2/V≤Q d ∧ (G^2/V=Q d ↔ d=best) := by
    let R := E (fun i => (d i-best i)^2)
    have decomp : R=Q d+2*(G/V)*C d-G^2/V := by
      rw [cross _ md]
      have pt i : (d i-best i)^2=(d i^2+2*(G/V)*(d i*H i))+(G/V)^2*H i^2 := by
        dsimp only [best]; ring
      dsimp only [R]; simp_rw [pt]; rw [lin,lin]; change _+_+(G/V)^2*V=_; dsimp only [Q]
      field_simp; ring
    have nn : 0≤R := Finset.sum_nonneg (fun i _ => mul_nonneg (wp i).le (sq_nonneg _))
    have down := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*(G/V) by positivity) cd
    refine ⟨by linarith only [decomp,nn,down],⟨?_,?_⟩⟩
    · intro eq; have rz : R=0 := by linarith only [eq,decomp,nn,down]
      funext i; have v := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (wp j).le (sq_nonneg (d j-best j)))).mp rz i (mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp v).resolve_left (wp i).ne'))
    · rintro rfl; exact qb.symm
  refine ⟨mean,cb,qb,bound,⟨?_,?_⟩⟩
  · rintro ⟨d,good,md,cd,eq⟩; exact ((bound d md cd).2.mp eq.symm) ▸ good
  · intro good; exact ⟨best,good,mean,cb.le,qb⟩

end InformationTheory
