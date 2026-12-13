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

/-- **Three paired discounts identify exponential rates despite unmeasured shared onset noise.**
Two mutually independent exponential waits, with positive rates listed in increasing (nonstrict)
order, start after a common random delay independent of both, whose positive Laplace transform is
unknown. Observe transforms of their minimum and maximum, not individual clocks. At any three
distinct positive discounts these paired readings determine the ordered private rates. Two
discounts can fail even with the same *whole minimum transform*: using a different exponential
onset gives two positive-rate models fitting all four readings at *any two prescribed discounts*,
but at no third positive discount. The equal-rate case needs no separation assumption.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies finite expectation, used here to
average over the winning clock. The three-discount inverse with common onset noise is proved
here. -/
theorem delayed_clock_extrema_discounts :
    let R := fun S P t : ℝ => P*(2*t+S)/(S*(t^2+S*t+P))
    let read := fun a b (g : ℝ → ℝ) t =>
      let s := a+b; let m := g t*s/(t+s)
      (m,m*R s (a*b) t)
    (∀ a b A B : ℝ,0<a → a≤b → 0<A → A≤B → ∀ g G : ℝ → ℝ,∀ t : Fin 3 → ℝ,
      (∀ i,0<t i ∧ 0<g (t i) ∧ 0<G (t i)) → Function.Injective t →
      (∀ i,read a b g (t i)=read A B G (t i)) → a=A ∧ b=B) ∧
      ∀ t u : ℝ,0<t → t<u → ∃ a b : ℝ,0<a ∧ a<b ∧ a+b≠3 ∧
        let f := read 1 2 (fun w => (a+b)/(a+b+w))
        let h := read a b (fun w => 3/(3+w))
        (∀ w>0,(f w).1=(h w).1) ∧ ∀ w>0,(f w=h w ↔ w=t ∨ w=u) := by
  intro R read; constructor
  · intro a b A B pa ab pA AB g G t pos inj eq
    let S := a+b; let P := a*b; let U := A+B; let V := A*B
    have pb := pa.trans_le ab; have pB := pA.trans_le AB
    have ps : 0<S := add_pos pa pb; have pp : 0<P := mul_pos pa pb
    have pu : 0<U := add_pos pA pB; have pv : 0<V := mul_pos pA pB
    have ratio i : R S P (t i)=R U V (t i) := by
      have m := congrArg Prod.fst (eq i); have w := congrArg Prod.snd (eq i)
      change g (t i)*S/(t i+S)=G (t i)*U/(t i+U) at m
      change g (t i)*S/(t i+S)*_=G (t i)*U/(t i+U)*_ at w; rw [←m] at w
      exact mul_left_cancel₀ (div_pos (mul_pos (pos i).2.1 ps) (add_pos (pos i).1 ps)).ne' w
    let Y := fun S P t : ℝ => (S*t+S^2-2*P)/(P*(2*t+S))
    have rat S P t (ps : 0<S) (pp : 0<P) (pt : 0<t) : Y S P t=(1/R S P t-1)/t := by
      dsimp [Y,R]; field_simp; ring
    let K := S*V-U*P; let J := U*V*(S^2-2*P)-S*P*(U^2-2*V)
    let L := S*U*(V-P)+2*(V*S^2-P*U^2)
    have poly i : 2*K*(t i)^2+L*t i+J=0 := by
      have y : Y S P (t i)=Y U V (t i) := by
        rw [rat _ _ _ ps pp (pos i).1,rat _ _ _ pu pv (pos i).1,ratio]
      have e := (div_eq_div_iff (mul_pos pp (by linarith [(pos i).1] : 0<2*t i+S)).ne'
        (mul_pos pv (by linarith [(pos i).1] : 0<2*t i+U)).ne').mp y
      dsimp only [K,L,J]; linear_combination e
    have vanish x y (ne : x≠y) (h : 2*K*x^2+L*x+J=0) (q : 2*K*y^2+L*y+J=0) : 2*K*(x+y)+L=0 := by
      apply (mul_eq_zero.mp (show (x-y)*(2*K*(x+y)+L)=0 by linear_combination h-q)).resolve_left
        (sub_ne_zero.mpr ne)
    have e := vanish _ _ (inj.ne (by decide : (0:Fin 3)≠1)) (poly 0) (poly 1)
    have f := vanish _ _ (inj.ne (by decide : (0:Fin 3)≠2)) (poly 0) (poly 2)
    have k := (mul_eq_zero.mp (show K*(t 1-t 2)=0 by linear_combination (e-f)/2)).resolve_right
      (sub_ne_zero.mpr (inj.ne (by decide : (1:Fin 3)≠2)))
    rw [k] at e; ring_nf at e
    have z := poly 0; rw [k,e] at z; ring_nf at z
    dsimp only [K] at k; dsimp only [L] at e; dsimp only [J] at z
    have su : S=U := by
      have van : P*U*(S-U)=0 := by linear_combination e-(U+2*S)*k
      exact sub_eq_zero.mp ((mul_eq_zero.mp van).resolve_left (mul_pos pp pu).ne')
    rw [←su] at k
    have pr := mul_left_cancel₀ ps.ne' (sub_eq_zero.mp k)
    dsimp only [S,U] at su; dsimp only [P,V] at pr
    have roots : (a-A)*(a-B)=0 := by linear_combination a*su+pr
    rcases mul_eq_zero.mp roots with l|l <;> constructor <;> linarith only [l,su,ab,AB]
  · intro t u pt tu; have pu := pt.trans tu
    let S := 12+8*(t+u)+6*t*u; let L := 18+10*(t+u)+6*t*u
    let P := 2*S*(3+2*u)*(3+2*t)/L
    have ps : 12<S := by dsimp only [S]; nlinarith only [pt,pu,mul_pos pt pu]
    have PS : 0<S := by linarith only [ps]
    have pl : 0<L := by dsimp only [L]; positivity
    have pp : 0<P := by dsimp only [P]; positivity
    have up : P<2*S := by
      apply (div_lt_iff₀ pl).mpr; dsimp only [L]; nlinarith only [PS,mul_pos PS pt,
        mul_pos PS pu,mul_pos (mul_pos PS pt) pu]
    have low : S<P := by
      apply (lt_div_iff₀ pl).mpr; dsimp only [L]; nlinarith only [mul_pos PS pt,
        mul_pos PS pu,mul_pos (mul_pos PS pt) pu]
    let d := sqrt (S^2-4*P)
    have rad : 0<S^2-4*P := by nlinarith only [up,mul_pos PS (sub_pos.mpr ps)]
    have pd : 0<d := sqrt_pos.mpr rad; have sq : d^2=S^2-4*P := sq_sqrt rad.le
    have high : d<S := by
      by_contra! h; nlinarith only [sq,pp,mul_nonneg (sub_nonneg.mpr h) (add_pos pd PS).le]
    have add : (S-d)/2+(S+d)/2=S := by ring
    have prod : (S-d)/2*((S+d)/2)=P := by nlinarith only [sq]
    refine ⟨(S-d)/2,(S+d)/2,by linarith only [high],by linarith only [pd],by linarith only [ps],?_⟩
    dsimp only [read]; norm_num only [show (1:ℝ)+2=3 by norm_num,one_mul]; rw [add,prod]
    have shared (w : ℝ) : S/(S+w)*3/(w+3)=3/(3+w)*S/(w+S) := by ring_nf
    refine ⟨fun w _ => shared w,?_⟩; intro w pw
    have left : 0<S/(S+w)*3/(w+3) := by positivity
    have c : 0<6*P-4*S := by linarith only [low,PS]
    have formula : P*(2*w+S)*3*(w^2+3*w+2)-2*(2*w+3)*S*(w^2+S*w+P)=
        (6*P-4*S)*w*(w-t)*(w-u) := by dsimp only [P]; field_simp [pl.ne']; dsimp only [S,L]; ring
    simp only [Prod.mk.injEq,←shared, true_and]
    change _*R 3 2 w=_*R S P w ↔ _
    rw [mul_right_inj' left.ne']; dsimp only [R]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    constructor
    · intro h; have z : (6*P-4*S)*w*(w-t)*(w-u)=0 := by linarith only [formula,h]
      rcases mul_eq_zero.mp z with h|h
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_pos c pw).ne'))
      · exact Or.inr (sub_eq_zero.mp h)
    · rintro (rfl|rfl) <;> simp only [sub_self,mul_zero,zero_mul] at formula <;>
        linarith only [formula]

end MathlibExt.Probability
