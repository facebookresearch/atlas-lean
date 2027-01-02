/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Two clean audits force a count gate's independence set to be a cross or the entire quadrant.**
Four independent bits are retained with positive weights $a,b,c,d,e$ according to their
number of successes. Test the first two bits for independence after retention and control
the positive odds $z,w$ of the other two bits. The determinant $D(z,w)$ below omits only
positive factors from the first two odds and normalization. Suppose the test finds
independence at $(x,v)$ and $(y,v)$ for distinct positive $x,y$. If the five weights are
geometric all settings are clean. Otherwise the only clean settings have $z=v$ or $w=v$:
repeating the original sweep on either axis can hide the dependence forever, whereas any
single test off both lines exposes it.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.26, p. 179, poses a conditional product-channel criterion.
Proved here: the complete independence locus after two successful count-gate audits.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem count_gate_independence_cross (a b c d e v x y : ℝ)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d) (pv : 0 < v)
    (px : 0 < x) (xy : x < y) :
    let M := fun a b c z w : ℝ => a+(z+w)*b+z*w*c
    let D := fun z w => M a b c z w*M c d e z w-(M b c d z w)^2
    D x v=0 → D y v=0 → ∀ z>0,∀ w>0,D z w=0 ↔
      (∃ r>0,b=a*r ∧ c=b*r ∧ d=c*r ∧ e=d*r) ∨ z=v ∨ w=v := by
  intro M D hx hy; let A := a+v*b; let B := b+v*c; let C := c+v*d; let E := d+v*e
  have hA : 0<A := by dsimp only [A]; positivity
  have hB : 0<B := by dsimp only [B]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  have py := px.trans xy
  let L := A*C-B^2; let T := A*E-B*C; let H := B*E-C^2
  have row s : D s v=L+T*s+H*s^2 := by dsimp only [D,M,L,T,H,A,B,C,E]; ring
  rw [row] at hx hy
  have lin : T= -H*(x+y) := by
    apply mul_right_cancel₀ (sub_pos.mpr xy).ne'; linear_combination hy-hx
  have const : L=H*x*y := by linear_combination hx-x*lin
  have conv : H=0 := by
    rcases lt_trichotomy H 0 with neg|h|pos
    · have ln : L<0 := const ▸ mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg px) py
      have r₁ : C/B<B/A := (div_lt_div_iff₀ hB hA).mpr (by dsimp only [L] at ln; linarith only [ln])
      have r₂ : E/C<C/B := (div_lt_div_iff₀ hC hB).mpr
        (by dsimp only [H] at neg; linarith only [neg])
      have t := (div_lt_div_iff₀ hC hA).mp (r₂.trans r₁); dsimp only [T] at lin
      exfalso; nlinarith only [t,lin,mul_neg_of_neg_of_pos neg (add_pos px py)]
    · exact h
    · have lp : 0<L := const ▸ mul_pos (mul_pos pos px) py
      have r₁ : B/A<C/B := (div_lt_div_iff₀ hA hB).mpr (by dsimp only [L] at lp; linarith only [lp])
      have r₂ : C/B<E/C := (div_lt_div_iff₀ hB hC).mpr
        (by dsimp only [H] at pos; linarith only [pos])
      have t := (div_lt_div_iff₀ hA hC).mp (r₁.trans r₂); dsimp only [T] at lin
      exfalso; nlinarith only [t,lin,mul_pos pos (add_pos px py)]
  rw [conv,zero_mul,zero_mul] at const; let r := B/A
  have rp : 0<r := div_pos hB hA; have aa : B=r*A := (div_mul_cancel₀ _ hA.ne').symm
  have bb : C=r*B := by
    apply mul_right_cancel₀ hA.ne'; dsimp only [L] at const
    linear_combination const+B*aa
  have cc : E=r*C := by
    apply mul_right_cancel₀ hB.ne'; dsimp only [H] at conv
    linear_combination conv+C*bb
  let l := fun a b : ℝ => b-r*a
  have block a b c (eq : b+v*c=r*(a+v*b)) : v*l b c= -l a b := by
    dsimp only [l]; linear_combination eq
  have j := block _ _ _ aa; have k := block _ _ _ bb; have h := block _ _ _ cc
  intro z zp w wp; let f := M a b c z w; let g := M b c d z w; let m := M c d e z w
  have fp : 0<f := by dsimp only [f,M]; positivity
  have gp : 0<g := by dsimp only [g,M]; positivity
  have poly : v^2*(g-r*f)=l a b*(v-z)*(v-w) := by
    dsimp only [f,g,M,l] at *; linear_combination (v*(z+w)-z*w)*j+v*z*w*k
  have rec' : v*(m-r*g)= -(g-r*f) := by
    dsimp only [f,g,m,M,l] at *; linear_combination j+(z+w)*k+z*w*h
  have det : v*(f*m-g^2)= -(f+v*g)*(g-r*f) := by linear_combination f*rec'
  have pos := add_pos fp (mul_pos pv gp); change f*m-g^2=0 ↔ _
  constructor
  · intro hit; rw [hit,mul_zero] at det
    have nul := (mul_eq_zero.mp det.symm).resolve_left (neg_ne_zero.mpr pos.ne')
    rw [nul,mul_zero] at poly; rcases mul_eq_zero.mp poly.symm with bad|last
    · rcases mul_eq_zero.mp bad with b0|first
      · left
        have c0 : l b c=0 :=
           (mul_eq_zero.mp (by simpa only [b0,neg_zero] using j)).resolve_left pv.ne'
        have d0 : l c d=0 :=
          (mul_eq_zero.mp (by simpa only [c0,neg_zero] using k)).resolve_left pv.ne'
        have e0 : l d e=0 :=
          (mul_eq_zero.mp (by simpa only [d0,neg_zero] using h)).resolve_left pv.ne'
        exact ⟨r,rp,by linarith only [sub_eq_zero.mp b0],by linarith only [sub_eq_zero.mp c0],
          by linarith only [sub_eq_zero.mp d0],by linarith only [sub_eq_zero.mp e0]⟩
      · exact Or.inr (Or.inl (sub_eq_zero.mp first).symm)
    · exact Or.inr (Or.inr (sub_eq_zero.mp last).symm)
  · rintro (⟨s,_,h₁,h₂,h₃,h₄⟩|rfl|rfl)
    · dsimp only [f,g,m,M]; rw [h₄,h₃,h₂,h₁]; ring
    all_goals have nul : g-r*f=0 := by
                apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 pv.ne')
                simpa only [sub_self,mul_zero,zero_mul] using poly
    all_goals exact (mul_eq_zero.mp (by simpa only [nul,mul_zero] using det)).resolve_left pv.ne'

end InformationTheory
