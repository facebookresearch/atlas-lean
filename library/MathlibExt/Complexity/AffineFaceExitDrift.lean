/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Four widths orient an exit drift hidden by an affine face-detection ratio.**
A nearest-neighbor walk on the integers stops at either end of an interval. At each interior
site, conditional on the past, the left-to-right step odds are $x>1$ in the reference model
and may be any positive $y$ in a rival. Registration probability depends only on width and
exit face. At width $3+k$ the ratio of upper- to lower-face registration efficiencies is
$a+kb$, positive in the measured arms; the rival uses $A+kB$. Read the registered upper
to lower exit odds from site one for $k=0,1,2$, and from site two at width three. Besides
the original fit the only possibility is $y=1/x$, and this fit exists exactly at
$2b=(x-1)a$. Its intercept is $a/x^3$ and its slope is $(1-x)a/(2x^4)$. Adding the site-one
reading at width six separates all fits, including that resonance. The odds formulas use
absorbing rather than reflecting faces. The algebra requires only positive intercepts and
allows arbitrary real affine slopes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite choices. The
width-dependent exit-odds ambiguity is derived here. -/
theorem affine_face_exit_drift (x y a b A B : ℝ) (px : 1 < x) (py : 0 < y)
    (pa : 0 < a) (pA : 0 < A) :
    let read := fun (x a b : ℝ) =>
      (a/(x+x^2),a*(1+x)/x^2,(a+b)/(x+x^2+x^3),(a+2*b)/(x+x^2+x^3+x^4))
    let last := fun (x a b : ℝ) => (a+3*b)/(x+x^2+x^3+x^4+x^5)
    (read x a b=read y A B ↔ (y=x ∧ A=a ∧ B=b) ∨
      (y=1/x ∧ 2*b=(x-1)*a ∧ A=a/x^3 ∧ B=(1-x)*a/(2*x^4))) ∧
      ((read x a b=read y A B ∧ last x a b=last y A B) ↔ y=x ∧ A=a ∧ B=b) := by
  intro read last; have xp : 0<x := zero_lt_one.trans px
  have shape (x a b : ℝ) (hx : 0<x) (ha : 0<a) :
      (read x a b).2.1/(read x a b).1=(1+x)^2/x := by
    dsimp only [read]; field_simp [hx.ne',ha.ne',(by positivity : 0<x+x^2).ne']
  have flip (z : ℝ) (pos : 0<z) :
      (1/z+(1/z)^2)*z^3=z+z^2 ∧ (1/z+(1/z)^2+(1/z)^3)*z^4=z+z^2+z^3 ∧
      (1/z+(1/z)^2+(1/z)^3+(1/z)^4)*z^5=z+z^2+z^3+z^4 ∧
      (1/z+(1/z)^2+(1/z)^3+(1/z)^4+(1/z)^5)*z^6=z+z^2+z^3+z^4+z^5 := by
    refine ⟨?_,?_,?_,?_⟩ <;> field_simp [pos.ne'] <;> ring
  have coeff (D Z c C s : ℝ) (p : 0<D) (q : 0<Z) (r : D=Z*s) : c/D=C/Z ↔ c=C*s := by
    rw [div_eq_div_iff p.ne' q.ne',r]; constructor
    · intro e; apply mul_right_cancel₀ q.ne'; linear_combination e
    · intro e; rw [e]; ring
  have inv := flip x xp; have rev : 0<1/x := one_div_pos.mpr xp
  have first : read x a b=read y A B ↔ (y=x ∧ A=a ∧ B=b) ∨
      (y=1/x ∧ 2*b=(x-1)*a ∧ A=a/x^3 ∧ B=(1-x)*a/(2*x^4)) := by
    constructor
    · intro e; have h := shape x a b xp pa; rw [e,shape y A B py pA] at h
      have f := (div_eq_div_iff py.ne' xp.ne').mp h
      have z : (y-x)*(x*y-1)=0 := by linear_combination f
      dsimp only [read] at e; simp only [Prod.mk.injEq] at e; obtain ⟨u,v,w,t⟩ := e
      rcases mul_eq_zero.mp z with h|h
      · have eq := sub_eq_zero.mp h; subst y
        have aa := (div_left_inj₀ (by positivity : 0<x+x^2).ne').mp u
        have bb := (div_left_inj₀ (by positivity : 0<x+x^2+x^3).ne').mp w
        exact Or.inl ⟨rfl,aa.symm,by linarith only [aa,bb]⟩
      · have eq : y=1/x := (eq_div_iff xp.ne').mpr (by linear_combination h)
        subst y; have r := (coeff _ _ _ _ _ (by positivity) (by positivity) inv.1.symm).mp u
        have s := (coeff _ _ _ _ _ (by positivity) (by positivity) inv.2.1.symm).mp w
        have v := (coeff _ _ _ _ _ (by positivity) (by positivity) inv.2.2.1.symm).mp t
        have k : (x-1)*(2*b-(x-1)*a)=0 := by linear_combination -v+2*x*s-x^2*r
        have b0 := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (sub_pos.mpr px).ne')
        exact Or.inr ⟨rfl,b0,(eq_div_iff (pow_ne_zero 3 xp.ne')).mpr r.symm,
          (eq_div_iff (by positivity : 2*x^4≠0)).mpr (by linear_combination -2*s+2*x*r+b0)⟩
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,b0,eq,eb⟩); · rfl
      have r := (eq_div_iff (pow_ne_zero 3 xp.ne')).mp eq
      have v := (eq_div_iff (by positivity : 2*x^4≠0)).mp eb
      dsimp only [read]; simp only [Prod.mk.injEq]
      refine ⟨(coeff _ _ _ _ _ (by positivity) (by positivity) inv.1.symm).mpr r.symm,?_,
        (coeff _ _ _ _ _ (by positivity) (by positivity) inv.2.1.symm).mpr ?_,
        (coeff _ _ _ _ _ (by positivity) (by positivity) inv.2.2.1.symm).mpr ?_⟩
      · rw [eq]; field_simp [xp.ne']; ring
      · linear_combination -x*r-v/2+b0/2
      · linear_combination -x^2*r-x*v+b0
  refine ⟨first,?_⟩; constructor
  · rintro ⟨h,t⟩; rcases first.mp h with h|⟨rfl,g,aa,bb⟩; · exact h
    dsimp only [last] at t
    have c := (coeff _ _ _ _ _ (by positivity) (by positivity) inv.2.2.2.symm).mp t
    have u := (eq_div_iff (pow_ne_zero 3 xp.ne')).mp aa
    have v := (eq_div_iff (by positivity : 2*x^4≠0)).mp bb
    have bad : a*(x-1)^3=0 := by linear_combination 2*c+2*x^3*u+3*x^2*v-3*g
    exact (mul_ne_zero pa.ne' (pow_ne_zero 3 (sub_pos.mpr px).ne') bad).elim
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.Probability
