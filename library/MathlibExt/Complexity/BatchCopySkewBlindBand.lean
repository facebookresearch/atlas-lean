/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **One copying line hides an entire variance band from pair and triple batch moments.**
Pair and triple batches have separate copying rates, each strictly between zero and one.
Independently of the scores, a batch chooses its mode at the rate given for its size. In
either mode and for both batch sizes the scores come from the same centered law with finite
third moment: iid draws in one mode, copies of a single draw in the other. Divide each
observed second or third moment of the total by its batch size. For nonzero source third
moment the four readings identify both moments and both rates, except when nine times the
pair variance equals eight times the triple variance in these units. There every variance
strictly between half and all the pair reading occurs, even among genuine two-point sources
with both probabilities and copying rates interior.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.14, p. 37, studies moments of scores. The batch-copy
calibration and its exceptional band are proved here. -/
theorem batch_copy_skew_blind_band (v s c d : ℝ) (pv : 0 < v) (ns : s ≠ 0)
    (pc : c ∈ Ioo (0 : ℝ) 1) (pd : d ∈ Ioo (0 : ℝ) 1) :
    let A := v*(1+c); let B := v*(1+2*d); let C := s*(1+3*c); let D := s*(1+8*d)
    let fit := fun V S t u : ℝ => 0<V ∧ t∈Ioo (0:ℝ) 1 ∧ u∈Ioo (0:ℝ) 1 ∧
      V*(1+t)=A ∧ V*(1+2*u)=B ∧ S*(1+3*t)=C ∧ S*(1+8*u)=D
    (9*A≠8*B → ∀ V S t u,fit V S t u ↔ V=v ∧ S=s ∧ t=c ∧ u=d) ∧
      (9*A=8*B → ∀ V : ℝ,(∃ S t u,fit V S t u) ↔ V∈Ioo (A/2) A) ∧
      ∀ V S t u,fit V S t u → ∃ a b w : ℝ,0<a ∧ 0<b ∧ w∈Ioo (0:ℝ) 1 ∧
        w*(-a)+(1-w)*b=0 ∧ w*(-a)^2+(1-w)*b^2=V ∧ w*(-a)^3+(1-w)*b^3=S := by
  intro A B C D fit
  have ref : fit v s c d := ⟨pv,pc,pd,rfl,rfl,rfl,rfl⟩
  have elim V S t u (f : fit V S t u) : C*V=S*(3*A-2*V) ∧ D*V=S*(4*B-3*V) := by
    obtain ⟨_,_,_,a,b,c,d⟩ := f
    exact ⟨by linear_combination -V*c+3*S*a,by linear_combination -V*d+4*S*b⟩
  have strong : 2*D-3*C≠0 ↔ 9*A≠8*B := by
    have a : v*(2*D-3*C)=s*(8*B-9*A) := by dsimp only [A,B,C,D]; ring
    constructor <;> intro ne h
    · apply ne
      exact (mul_eq_zero.mp (show v*(2*D-3*C)=0 by rw [a,←h,sub_self,mul_zero])).resolve_left pv.ne'
    · apply ne
      have e := (mul_eq_zero.mp (show s*(8*B-9*A)=0 by rw [←a,h,mul_zero])).resolve_left ns
      exact (sub_eq_zero.mp e).symm
  have a0 : 0<A := mul_pos pv (by linarith only [pc.1])
  have b0 : 0<B := mul_pos pv (by linarith only [pd.1])
  refine ⟨?_,?_,?_⟩
  · intro ne V S t u; constructor
    · intro f; obtain ⟨l,r⟩ := elim _ _ _ _ f; obtain ⟨L,R⟩ := elim _ _ _ _ ref
      have relation v s (p : 0<v) (a : C*v=s*(3*A-2*v)) (b : D*v=s*(4*B-3*v)) :
          (2*D-3*C)*v=3*A*D-4*B*C := by
        apply mul_right_cancel₀ p.ne'
        linear_combination (4*B-3*v)*a-(3*A-2*v)*b
      have eq := mul_left_cancel₀ (strong.mpr ne)
        ((relation _ _ f.1 l r).trans (relation _ _ pv L R).symm)
      subst V; obtain ⟨_,_,_,ft,fu,fs,_⟩ := f
      have tEq := mul_left_cancel₀ pv.ne' ft; have uEq := mul_left_cancel₀ pv.ne' fu
      have t0 : t=c := by linarith only [tEq]
      have u0 : u=d := by linarith only [uEq]
      subst t u; exact ⟨rfl,mul_right_cancel₀ (by linarith only [pc.1] : 1+3*c≠0) fs,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ref
  · intro blind V; constructor
    · rintro ⟨S,t,u,v0,ht,_,a,_⟩; constructor <;>
        nlinarith only [a,v0,mul_pos v0 ht.1,mul_pos v0 (sub_pos.mpr ht.2)]
    · intro h; have pos : 0<V := by linarith only [a0,h.1]
      have denom : 0<3*A-2*V := by linarith only [a0,h.2]
      have z : 2*D=3*C := by by_contra! bad; exact strong.mp (sub_ne_zero.mpr bad) blind
      let S := C*V/(3*A-2*V)
      have step : S*(3*A-2*V)=C*V := div_mul_cancel₀ _ denom.ne'
      have tri : S*(1+3*(A/V-1))=C := by
        apply mul_right_cancel₀ pos.ne'
        have e := div_mul_cancel₀ A pos.ne'; linear_combination step+3*S*e
      have rel : 1+8*((B/V-1)/2)=3/2*(1+3*(A/V-1)) := by
        field_simp; linarith only [blind]
      refine ⟨C*V/(3*A-2*V),A/V-1,(B/V-1)/2,pos,?_,?_,?_,?_,?_,?_⟩
      · constructor
        · exact sub_pos.mpr ((one_lt_div pos).mpr h.2)
        · have x := (div_lt_iff₀ pos).mpr (show A<2*V by linarith only [h.1]); linarith only [x]
      · have l : 1<B/V := (one_lt_div pos).mpr (by linarith only [blind,h.2,a0])
        have u : B/V<3 := (div_lt_iff₀ pos).mpr (by linarith only [blind,h.1,a0])
        constructor <;> linarith only [l,u]
      · field_simp; ring
      · field_simp; ring
      · exact tri
      · change S*_=D; rw [rel]; linarith only [congrArg (fun c : ℝ => 3*c/2) tri,z]
  · intro V S t u f; have p := f.1; let z := S/V; let R := sqrt (z^2+4*V)
    have sq : R^2=z^2+4*V := sq_sqrt (by positivity)
    have greater : |z|<R := by
      have non : 0≤R := sqrt_nonneg _; nlinarith only [sq,sq_abs z,p,non,abs_nonneg z]
    let a := (R-z)/2; let b := (R+z)/2
    have aa : 0<a := by dsimp only [a]; linarith only [le_abs_self z,greater]
    have bb : 0<b := by dsimp only [b]; linarith only [neg_le_abs z,greater]
    have ab : a*b=V := by dsimp only [a,b]; nlinarith only [sq]
    have diff : b-a=z := by dsimp only [a,b]; ring
    refine ⟨a,b,b/(a+b),aa,bb,⟨div_pos bb (add_pos aa bb),
      (div_lt_one (add_pos aa bb)).mpr (by linarith only [aa])⟩,?_,?_,?_⟩
    · field_simp; ring
    · rw [←ab]; field_simp; ring
    · have e : a*b*(b-a)=S := by rw [ab,diff]; dsimp only [z]; field_simp
      rw [←e]; field_simp; ring

end MathlibExt.Probability
