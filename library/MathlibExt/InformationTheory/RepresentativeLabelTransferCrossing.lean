/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace InformationTheory

/-- **An untouched label identifies an equalizing transfer even on an uncalibrated impact scale.**
Make three iid draws from the same discrete law and report a uniformly chosen distinct label
among them. A label of mass $p$ is reported with probability $p(1+(S-p)/2)$, where $S$ is the
sum of squared masses. The starting masses $a,b$, with $0<b<a$ and $a+b<1$, and the squared
mass sum $S\ge a^2+b^2$ are known. Move a positive amount $e$ from $a$ to $b$, no further than
equalization, and let $T$ be the squared mass sum afterwards. The monitor divides each change
in reporting probability by that label's original positive mass, then applies one unknown
positive gain $g$ and one real offset to all readings. Let $c$ be the untouched reading, that
is the raw offset plus $g(T-S)/2$. Donor, receiver and one unchanged label identify the
transfer, the gain and $c$, hence also the raw offset. Without the unchanged reading any two
admissible transfer amounts can match on the two moved labels. The stated formulas use the
recipient and donor contrasts relative to the untouched reading.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.5, p. 266, considers a finite-alphabet source.
Proved here: identification and its two-reading obstruction under affine impact calibration.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem representative_label_transfer_crossing (a b S : ℝ) (hb : 0 < b) (ba : b < a)
    (cap : a + b < 1) (energy : a ^ 2 + b ^ 2 ≤ S) :
    let valid := fun e : ℝ => 0<e ∧ 2*e≤a-b
    let T := fun e : ℝ => S-2*e*(a-b-e)
    let d := fun e : ℝ => e*(2+T e-2*a+e)/(2*a)
    let r := fun e : ℝ => e*(2+T e-2*b-e)/(2*b)
    let obs := fun e g c : ℝ => (![c-g*d e,c+g*r e,c] : Fin 3 → ℝ)
    ∀ e f : ℝ,valid e → valid f →
      (∀ g G c C : ℝ,0<g → 0<G → (obs e g c=obs f G C ↔ e=f ∧ g=G ∧ c=C)) ∧
      ∃ G>0,∃ C : ℝ,obs e 1 0 0=obs f G C 0 ∧ obs e 1 0 1=obs f G C 1 := by
  intro valid T d r obs e f ve vf; have ap := hb.trans ba
  let den := fun x : ℝ => 2+T x-2*a+x
  let num := fun x : ℝ => 2+T x-2*b-x
  have tp x (v : valid x) : 0≤T x := by
    dsimp only [T]; nlinarith only [energy,sq_nonneg (a-x),sq_nonneg (b+x)]
  have dp x (v : valid x) : 0<den x := by dsimp only [den]; linarith only [tp x v,cap,hb,v.1]
  have np x (v : valid x) : 0<num x := by
    dsimp only [num]; linarith only [tp x v,cap,ba,v.2]
  have dpos x (v : valid x) : 0<d x := div_pos (mul_pos v.1 (dp x v)) (by positivity)
  have rpos x (v : valid x) : 0<r x := div_pos (mul_pos v.1 (np x v)) (by positivity)
  have factor : 0<2+S-a-b-2*(a-b-e)*(a-b-f) := by
    have z : (a-b-e)*(a-b-f)≤(a-b)^2 := by
      rw [pow_two]; exact mul_le_mul (by linarith only [ve.1]) (by linarith only [vf.1])
        (by linarith only [vf.1,vf.2]) (sub_nonneg.mpr ba.le)
    have ss : (a-b)^2<1 := by
      nlinarith only [mul_pos (by linarith : 0<1-(a-b)) (by linarith : 0<1+(a-b))]
    nlinarith only [z,ss,energy,mul_pos ap hb,cap]
  constructor
  · intro g G c C gp Gp; constructor
    · intro reads; have c0 : c=C := congrFun reads 2
      have h0 : c-g*d e=C-G*d f := congrFun reads 0
      have h1 : c+g*r e=C+G*r f := congrFun reads 1
      have h : g*d e=G*d f := by linarith only [h0,c0]
      have j : g*r e=G*r f := by linarith only [h1,c0]
      have cross : d f*r e=d e*r f := by
        apply mul_left_cancel₀ gp.ne'; linear_combination d f*j-r f*h
      have m : den f*num e=den e*num f := by
        change (f*den f/(2*a))*(e*num e/(2*b))=(e*den e/(2*a))*(f*num f/(2*b)) at cross
        field_simp [ap.ne',hb.ne'] at cross
        apply mul_left_cancel₀ (mul_pos ve.1 vf.1).ne'; linear_combination cross
      have z : (f-e)*(2+S-a-b-2*(a-b-e)*(a-b-f))=0 := by
        dsimp only [den,num,T] at m; linear_combination m/2
      have ef := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right factor.ne')
      subst f; exact ⟨rfl,mul_right_cancel₀ (dpos e ve).ne' h,c0⟩
    · rintro ⟨rfl,rfl,rfl⟩; rfl
  · let G := (d e+r e)/(d f+r f); have bot := add_pos (dpos f vf) (rpos f vf)
    have Gp : 0<G := div_pos (add_pos (dpos e ve) (rpos e ve)) bot
    have val : G*(d f+r f)=d e+r e := div_mul_cancel₀ _ bot.ne'
    refine ⟨G,Gp,G*d f-d e,?_,?_⟩ <;> dsimp [obs] <;> linarith only [val]

end InformationTheory
