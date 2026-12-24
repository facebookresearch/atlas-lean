/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Three anonymous disagreement pairs can hide just one reciprocal pair of common odds doses.**
Six independent readers are matched in three known pairs. Multiply all yes odds by $s>0$;
report only how many pairs disagree. In a pair of base odds $a,b$, write $u=1/(a+b)$
and $v=ab/(a+b)$. Its agreement odds against disagreement are $u/s+vs$. Use the dose
unit in which the three $u$'s and three $v$'s have equal sums. Relative to all three
pairs disagreeing, the count cells are the elementary symmetric functions of these odds.
For triples with different threefold products, distinct doses can match only if reciprocal.
For such a reciprocal pair the two pair-product sums must agree, and the mixed-product
equation below is necessary and sufficient. At most one dose above one has a twin.
This is possible with strictly
positive, unequal odds in all three pairs: the displayed physical example hides dose
two versus one half and no other unequal doses. Positive $u,v$ with $4uv<1$ always
come from two distinct positive base odds. The algebraic test uses only equal positive
coordinate sums and unequal threefold products.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite sampling. The
mirrored-dose criterion, uniqueness and realizability are proved here. -/
theorem anonymous_disagreement_dose_twins :
    let add := fun f : Fin 3 → ℝ => f 0+f 1+f 2
    let two := fun f : Fin 3 → ℝ => f 0*f 1+f 1*f 2+f 2*f 0
    let three := fun f : Fin 3 → ℝ => f 0*f 1*f 2
    let cross := fun (u v : Fin 3 → ℝ) => v 0*u 1*u 2+u 0*v 1*u 2+u 0*u 1*v 2
    let cell := fun (u v : Fin 3 → ℝ) s i => u i/s+v i*s
    let obs := fun u v s => let r := cell u v s; (add r,two r,three r)
    (∀ u v : ℝ,0<u → 0<v → 4*u*v<1 → ∃ a b : ℝ,0<a ∧ a<b ∧
      1/(a+b)=u ∧ a*b/(a+b)=v) ∧
      (∀ u v : Fin 3 → ℝ,0<add u → add u=add v → three u≠three v →
        (∀ s t : ℝ,0<s → 0<t → (obs u v s=obs u v t ↔ s=t ∨ s*t=1 ∧ two u=two v ∧
          (three u-three v)*(s^2+1+1/s^2)+(cross u v-cross v u)=0)) ∧
        ∀ s t : ℝ,1<s → 1<t → obs u v s=obs u v (1/s) →
          obs u v t=obs u v (1/t) → s=t) ∧
          let U : Fin 3 → ℝ := ![7/15,10/15,1/15]; let V : Fin 3 → ℝ := ![2/15,5/15,11/15]
          (∀ i,0<U i ∧ 0<V i ∧ 4*U i*V i<1) ∧ ∀ s t : ℝ,0<s → 0<t →
            (obs U V s=obs U V t ↔ s=t ∨ (s=2 ∧ t=1/2) ∨ (s=1/2 ∧ t=2)) := by
  intro add two three cross cell obs
  have cls (u v : Fin 3 → ℝ) (pos : 0<add u) (norm : add u=add v)
      (s t : ℝ) (ps : 0<s) (pt : 0<t) :
      obs u v s=obs u v t ↔ s=t ∨ s*t=1 ∧ two u=two v ∧
        (three u-three v)*(s^2+1+1/s^2)+(cross u v-cross v u)=0 := by
    have read1 x (p : 0<x) : add (cell u v x)=add u*(1/x+x) := by
      calc _ = add u/x+add v*x := by dsimp only [add,cell]; ring
           _ = _ := by rw [←norm]; ring
    let z := s^2
    have sym2 : (two (cell u v s)-two (cell u v (1/s)))*s^2=
        (1-z^2)*(two u-two v) := by
      dsimp only [two,cell,z]; field_simp [ps.ne']; ring
    have sym3 : (three (cell u v s)-three (cell u v (1/s)))*s^3=
        (1-z)*((three u-three v)*(1+z+z^2)+z*(cross u v-cross v u)) := by
      dsimp only [three,cell,z,cross]; field_simp [ps.ne']; ring
    have mid : ((three u-three v)*(s^2+1+1/s^2)+(cross u v-cross v u))*z=
        (three u-three v)*(1+z+z^2)+z*(cross u v-cross v u) := by
      dsimp only [z]; field_simp [ps.ne']; ring
    constructor
    · intro eq; by_cases st : s=t
      · exact Or.inl st
      right; obtain ⟨e,f,g⟩ := (show add (cell u v s)=add (cell u v t) ∧
        two (cell u v s)=two (cell u v t) ∧ three (cell u v s)=three (cell u v t) from
        by simpa only [obs,Prod.mk.injEq] using eq)
      rw [read1 s ps,read1 t pt] at e
      have fac : (s-t)*(s*t-1)=0 := by
        have e := mul_left_cancel₀ pos.ne' e; field_simp [ps.ne',pt.ne'] at e; linear_combination e
      have product := sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_left (sub_ne_zero.mpr st))
      have dose : t=1/s := (eq_div_iff ps.ne').mpr (mul_comm t s ▸ product)
      have nz : z≠1 := by
        intro h; have h' : s=1 := by dsimp only [z] at h; nlinarith only [h,ps]
        apply st; rw [dose,h']; norm_num
      have nz2 : 1-z^2≠0 := by
        have p : 0<z := sq_pos_of_pos ps; intro n; apply nz; nlinarith only [p,n]
      rw [dose] at f g; rw [f,sub_self,zero_mul] at sym2; rw [g,sub_self,zero_mul] at sym3
      have A := (mul_eq_zero.mp sym2.symm).resolve_left nz2
      have B := (mul_eq_zero.mp sym3.symm).resolve_left (sub_ne_zero.mpr nz.symm)
      exact ⟨product,sub_eq_zero.mp A,(mul_eq_zero.mp (mid.trans B)).resolve_right
        (pow_ne_zero _ ps.ne')⟩
    · rintro (rfl|⟨prod,second,last⟩); · rfl
      have t0 : t=1/s := (eq_div_iff ps.ne').mpr (mul_comm t s ▸ prod); rw [t0]
      have e1 : add (cell u v s)=add (cell u v (1/s)) := by
        rw [read1 s ps,read1 _ (one_div_pos.mpr ps),one_div_one_div]; ring
      rw [second,sub_self,mul_zero] at sym2; rw [last,zero_mul] at mid; rw [←mid,mul_zero] at sym3
      have e2 := sub_eq_zero.mp ((mul_eq_zero.mp sym2).resolve_right (pow_ne_zero _ ps.ne'))
      have e3 := sub_eq_zero.mp ((mul_eq_zero.mp sym3).resolve_right (pow_ne_zero _ ps.ne'))
      exact Prod.ext e1 (Prod.ext e2 e3)
  refine ⟨?_,?_,?_⟩
  · intro u v pu pv small; let z := √(1-4*u*v)
    have zs : z^2=1-4*u*v := Real.sq_sqrt (by linarith only [small])
    have zp : 0<z := Real.sqrt_pos.mpr (by linarith only [small])
    have zu : z<1 := by nlinarith only [zs,zp,mul_pos pu pv]
    refine ⟨(1-z)/(2*u),(1+z)/(2*u),div_pos (sub_pos.mpr zu) (by positivity),
      (div_lt_div_iff_of_pos_right (by positivity : 0<2*u)).mpr (by linarith),?_,?_⟩
    · field_simp [pu.ne']; ring
    · field_simp [pu.ne']; linear_combination -zs
  · intro u v pos norm ne; refine ⟨cls u v pos norm,?_⟩
    intro s t ps pt es et
    have zero x (px : 1<x) (e : obs u v x=obs u v (1/x)) :
        (three u-three v)*(x^2+1+1/x^2)+(cross u v-cross v u)=0 := by
      have pp : 0<x := by linarith only [px]
      rcases (cls _ _ pos norm _ _ pp (one_div_pos.mpr pp)).mp e with h|h
      · have small : 1/x<1 := (div_lt_one pp).mpr px
        linarith only [px,h,small]
      · exact h.2.2
    have g := zero _ ps es; have h := zero _ pt et
    have e : s^2+1+1/s^2=t^2+1+1/t^2 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linarith only [g,h]
    have f : (s^2-t^2)*(s^2*t^2-1)=0 := by field_simp at e; linear_combination e
    have sg : 1<s^2 := by nlinarith only [ps,sq_nonneg (s-1)]
    have tg : 1<t^2 := by nlinarith only [pt,sq_nonneg (t-1)]
    have prod : 1<s^2*t^2 := lt_of_lt_of_le sg (le_mul_of_one_le_right (sq_nonneg s) tg.le)
    have a := (mul_eq_zero.mp f).resolve_right (sub_ne_zero.mpr prod.ne')
    nlinarith only [a,ps,pt]
  · intro U V; constructor
    · intro i; fin_cases i <;> norm_num [U,V]
    · intro s t ps pt; rw [cls U V (by norm_num [U,add]) (by norm_num [U,V,add]) s t ps pt]
      norm_num [U,V,two,three,cross]; constructor
      · rintro (same|⟨prod,eq⟩); · exact Or.inl same
        have roots : (s^2-4)*(4*s^2-1)=0 := by field_simp [ps.ne'] at eq; nlinarith only [eq]
        rcases mul_eq_zero.mp roots with h|h
        · right; left; have eqs : s=2 := by nlinarith only [h,ps]
          exact ⟨eqs,by rw [eqs] at prod; linarith⟩
        · right; right; have eqs : s=1/2 := by nlinarith only [h,ps]
          exact ⟨eqs,by rw [eqs] at prod; linarith⟩
      · rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

end MathlibExt.Probability
