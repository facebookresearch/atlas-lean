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

/-- **Four factorial moments separate a count component from structural zeros and singletons.**
A negative-binomial component of positive mean $m$ and dispersion step $d>0$ has
successive factorial-moment multipliers $m,m+d,m+2d,m+3d$. Mix it with positive
masses at zero and one. For target factorial moments $A,B,C,D$ of orders one through
four, with $B,C>0$, set $u=C/B$, $v=D/C$. The only candidate step and mean are
$v-u$ and $3u-2v$. The second moment determines the component mass; subtracting its
mean contribution from $A$ determines the singleton mass. Strict positivity of the
five resulting parameters is necessary and sufficient, not merely a moment inequality.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, relates moments and dispersion for a sign-valued
measurement. A four-factorial-moment feasibility test for a negative-binomial component mixed
with two structural counts is proved here. -/
theorem two_atom_count_inflation (A B C D : ℝ) (pB : 0 < B) (pC : 0 < C) :
    let u := C/B; let v := D/C; let d := v-u; let m := 3*u-2*v
    let w := B/(m*(m+d)); let s := A-w*m; let t := 1-w-s
    let good := fun (m d w s t : ℝ) => 0<m ∧ 0<d ∧ 0<w ∧ 0<s ∧ 0<t ∧ w+s+t=1
    let fit := fun m d w s t => good m d w s t ∧ A=w*m+s ∧ B=w*m*(m+d) ∧
      C=w*m*(m+d)*(m+2*d) ∧ D=w*m*(m+d)*(m+2*d)*(m+3*d)
    ((∃ m d w s t,fit m d w s t) ↔ 0<m ∧ 0<d ∧ 0<w ∧ 0<s ∧ 0<t) ∧
      ∀ M E W S T,fit M E W S T ↔ (0<m ∧ 0<d ∧ 0<w ∧ 0<s ∧ 0<t) ∧
        M=m ∧ E=d ∧ W=w ∧ S=s ∧ T=t := by
  intro u v d m w s t good fit
  have ifpos (h : 0<m ∧ 0<d ∧ 0<w ∧ 0<s ∧ 0<t) : fit m d w s t := by
    have first : B=w*m*(m+d) := by dsimp only [w]; field_simp [h.1.ne',(add_pos h.1 h.2.1).ne']
    have ru : m+2*d=u := by dsimp only [m,d]; ring
    have rv : m+3*d=v := by dsimp only [m,d]; ring
    have second : C=B*u := by dsimp only [u]; field_simp [pB.ne']
    have third : D=C*v := by dsimp only [v]; field_simp [pC.ne']
    refine ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,by dsimp only [t]; ring⟩,?_,first,?_,?_⟩
    · dsimp only [s]; ring
    · rw [ru,←first,←second]
    · rw [rv,ru,←first,←second,←third]
  have classify M E W S T : fit M E W S T ↔ (0<m ∧ 0<d ∧ 0<w ∧ 0<s ∧ 0<t) ∧
      M=m ∧ E=d ∧ W=w ∧ S=s ∧ T=t := by
    constructor
    · rintro ⟨⟨pM,pE,pW,pS,pT,unit⟩,aa,bb,cc,dd⟩
      have e1 : u=M+2*E := (div_eq_iff pB.ne').mpr (by rw [bb,cc]; ring)
      have e2 : v=M+3*E := (div_eq_iff pC.ne').mpr (by rw [cc,dd]; ring)
      have de : d=E := by dsimp only [d]; linarith only [e1,e2]
      have mm : m=M := by dsimp only [m]; linarith only [e1,e2]
      have ww : w=W := by
        dsimp only [w]; rw [mm,de]; apply (div_eq_iff (mul_pos pM (add_pos pM pE)).ne').mpr
        linarith only [bb]
      have ss : s=S := by dsimp only [s]; rw [mm,ww]; linarith only [aa]
      have tt : t=T := by dsimp only [t]; rw [ww,ss]; linarith only [unit]
      exact ⟨⟨mm ▸ pM,de ▸ pE,ww ▸ pW,ss ▸ pS,tt ▸ pT⟩,mm.symm,de.symm,ww.symm,ss.symm,tt.symm⟩
    · rintro ⟨h,rfl,rfl,rfl,rfl,rfl⟩; exact ifpos h
  exact ⟨⟨fun ⟨M,E,W,S,T,h⟩ => ((classify M E W S T).mp h).1,
    fun h => ⟨m,d,w,s,t,ifpos h⟩⟩,classify⟩

end MathlibExt.Probability
