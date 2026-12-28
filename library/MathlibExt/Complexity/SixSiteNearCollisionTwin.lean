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

/-- **Three overlapping near-cell audits leave one possible rescaling of a six-site law.**
On a six-site ring the positive masses in order are $m+a,n+b,z,m-a,n-b,z$, with
$z=1/2-m-n>0$, $0<|a|<m$ and $0<|b|<n$. For the length-three windows starting at the
first three sites, read the probability of landing inside, and the probability that two
independent draws coincide inside, the latter multiplied by one unknown positive gain.
All fits have the same signed contrasts $a,b$. Apart from the original fit, the only
candidate scales $m,n$ by the common factor $(1/4+a^2+b^2)/(m^2+n^2+(m+n)^2)$ and divides
the gain by that factor. This alternate fits exactly when its six masses are positive;
it is distinct unless the factor is one. No individual site or collision within the
complement of a window has to be counted.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The three-window collision-scale alternative is derived here. -/
theorem six_site_near_collision_twin (m n a b g : ℝ) (pa : a ≠ 0) (pb : b ≠ 0)
    (pm : |a| < m) (pn : |b| < n) (room : m + n < 1 / 2) (pg : 0 < g) :
    let z := fun m n : ℝ => 1/2-m-n
    let win := fun g u v w : ℝ => (u+v+w,g*(u^2+v^2+w^2))
    let read := fun m n a b g : ℝ => (win g (m+a) (n+b) (z m n),
      win g (n+b) (z m n) (m-a),win g (z m n) (m-a) (n-b))
    let k := (1/4+a^2+b^2)/(m^2+n^2+(m+n)^2)
    let ok := fun M N A B G : ℝ => |A|<M ∧ |B|<N ∧ M+N<1/2 ∧ 0<G
    ok m n a b g ∧ (∀ M N A B G,ok M N A B G → (read M N A B G=read m n a b g ↔ A=a ∧ B=b ∧
      ((M=m ∧ N=n ∧ G=g) ∨ (M=k*m ∧ N=k*n ∧ G=g/k)))) ∧
      ((∃ M N A B G,ok M N A B G ∧ read M N A B G=read m n a b g ∧ M≠m) ↔
        k≠1 ∧ |a|<k*m ∧ |b|<k*n ∧ k*(m+n)<1/2) := by
  intro z win read k ok
  have mp := (abs_nonneg a).trans_lt pm; have np := (abs_nonneg b).trans_lt pn
  let den := m^2+n^2+(m+n)^2; let num := 1/4+a^2+b^2
  have pd : 0<den := by dsimp only [den]; positivity
  have pk : 0<k := div_pos (by positivity) pd
  have kd : k*den=num := div_mul_cancel₀ _ pd.ne'
  have id (t : ℝ) : (t*m+a)^2+(t*n+b)^2+(z (t*m) (t*n))^2-
        t*((m+a)^2+(n+b)^2+(z m n)^2)=(t-1)*(t*den-num) := by dsimp only [z,den,num]; ring
  have rule M N A B G (h : ok M N A B G) : read M N A B G=read m n a b g ↔ A=a ∧ B=b ∧
      ((M=m ∧ N=n ∧ G=g) ∨ (M=k*m ∧ N=k*n ∧ G=g/k)) := by
    constructor
    · intro e; dsimp only [read,win] at e; simp only [Prod.mk.injEq] at e
      obtain ⟨⟨s0,v0⟩,⟨s1,v1⟩,s2,v2⟩ := e
      have aa : A=a := by linear_combination (s0-s1)/2
      have bb : B=b := by linear_combination (s1-s2)/2
      subst A; subst B; refine ⟨rfl,rfl,?_⟩
      have mm : G*M=g*m := by apply mul_right_cancel₀ pa; linear_combination (v0-v1)/4
      have nn : G*N=g*n := by apply mul_right_cancel₀ pb; linear_combination (v1-v2)/4
      let t := g/G; have Gp := h.2.2.2; have tg : t*G=g := div_mul_cancel₀ _ Gp.ne'
      have Mv : M=t*m := by apply mul_left_cancel₀ Gp.ne'; linear_combination mm-m*tg
      have Nv : N=t*n := by apply mul_left_cancel₀ Gp.ne'; linear_combination nn-n*tg
      rw [Mv,Nv,←tg] at v0
      have root : (t-1)*(t*den-num)=0 := by
        apply mul_left_cancel₀ Gp.ne'; linear_combination v0-G*(id t)
      rcases mul_eq_zero.mp root with e|e
      · have one := sub_eq_zero.mp e; rw [one,one_mul] at Mv Nv tg; exact Or.inl ⟨Mv,Nv,tg⟩
      · have same := mul_right_cancel₀ pd.ne' ((sub_eq_zero.mp e).trans kd.symm)
        rw [same] at Mv Nv tg
        exact Or.inr ⟨Mv,Nv,(eq_div_iff pk.ne').mpr (by linear_combination tg)⟩
    · rintro ⟨aa,bb,either⟩; rw [aa,bb]; rcases either with ⟨l,r,p⟩|⟨l,r,p⟩
      · rw [l,r,p]
      · rw [l,r,p]; have first := id k; rw [kd,sub_self,mul_zero] at first
        have scale : g/k*k=g := div_mul_cancel₀ _ pk.ne'
        have same (v V : ℝ) (e : V=k*v) : (g/k)*V=g*v := by rw [e,←mul_assoc,scale]
        dsimp only [read,win,z] at first ⊢; simp only [Prod.mk.injEq]
        refine ⟨⟨by ring,?_⟩,⟨by ring,?_⟩,by ring,?_⟩ <;>
          apply same <;> linear_combination first
  refine ⟨⟨pm,pn,room,pg⟩,rule,?_⟩; constructor
  · rintro ⟨M,N,A,B,G,h,e,ne⟩; obtain ⟨rfl,rfl,id|tw⟩ := (rule _ _ _ _ _ h).mp e
    · exact (ne id.1).elim
    · obtain ⟨rfl,rfl,rfl⟩ := tw; exact ⟨fun one => ne (by rw [one,one_mul]),h.1,h.2.1,
        by linarith only [h.2.2.1]⟩
  · rintro ⟨ne,lo,hi,tot⟩; have h : ok (k*m) (k*n) a b (g/k) :=
      ⟨lo,hi,by linarith only [tot],div_pos pg pk⟩
    refine ⟨_,_,_,_,_,h,(rule _ _ _ _ _ h).mpr ⟨rfl,rfl,Or.inr ⟨rfl,rfl,rfl⟩⟩,?_⟩
    exact fun e => ne (mul_right_cancel₀ mp.ne' (show k*m=1*m by simpa using e))

end MathlibExt.Probability
