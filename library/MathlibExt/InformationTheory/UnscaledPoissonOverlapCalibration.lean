/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory

/-- **Three within-total Poisson ratios leave exactly one overlap calibration free.**
Two counters have disjoint private windows of the same length and one shared window of
$r>0$ times that length. A source uses one of two positive private means $a<b$; conditional
on the type, counts on the three disjoint pieces are independent and Poisson. Let $w$ in
$(0,1)$ be the fast type's share of observations with counts $(1,0)$, not its prior share.
At each total $n=2,3,4$ observe the frequency of $(n-1,1)$ relative to $(n,0)$. Each total
may have its own unknown normalization. Two experiments with the stated positive, ordered
means agree on all three ratios exactly when their $a/r$, $b/r$ and $w$ agree. In particular
the shared-window ratio can still vary. Also observing the frequency of $(2,0)$ relative to
$(1,0)$ distinguishes all four parameters.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, Exercise I.17, p. 178, uses independent Poisson counts with a common mean.
Proved here: the exact ambiguity and the cross-total calibration for two overlapping windows.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unscaled_poisson_overlap_calibration (a b r w A B R W : ℝ)
    (orig : 0 < a ∧ a < b ∧ 0 < r ∧ w ∈ Set.Ioo (0 : ℝ) 1)
    (rival : 0 < A ∧ A < B ∧ 0 < R ∧ W ∈ Set.Ioo (0 : ℝ) 1) :
    let T:=fun a b w (j : ℕ)=>(1-w)*a^j+w*b^j
    let obs:=fun a b r w=>let t:=T a b w
      ((t 1+r)/(t 1/2),(t 2/2+r*t 1)/(t 2/6),(t 3/6+r*t 2/2)/(t 3/24))
    let cross:=fun a b w=>T a b w 1/2
    (obs a b r w=obs A B R W ↔ a/r=A/R ∧ b/r=B/R ∧ w=W) ∧
      (obs a b r w=obs A B R W ∧ cross a b w=cross A B W ↔ a=A ∧ b=B ∧ r=R ∧ w=W) := by
  intro T obs cross
  let M:=fun (a b r w : ℝ) (j : ℕ)=>(1-w)*(a/r)^j+w*(b/r)^j
  rcases orig with ⟨pa,ab,pr,wp,wu⟩; rcases rival with ⟨pA,AB,pR,Wp,Wu⟩
  let x:=a/r; let y:=b/r; let X:=A/R; let Y:=B/R
  have px : 0<x := div_pos pa pr; have pX : 0<X := div_pos pA pR
  have xy : x<y := (div_lt_div_iff_of_pos_right pr).mpr ab
  have XY : X<Y := (div_lt_div_iff_of_pos_right pR).mpr AB
  let m:=M a b r w; let n:=M A B R W
  have pm j : 0<m j := add_pos (mul_pos (sub_pos.mpr wu) (pow_pos px j))
    (mul_pos wp (pow_pos (px.trans xy) j))
  have pn j : 0<n j := add_pos (mul_pos (sub_pos.mpr Wu) (pow_pos pX j))
    (mul_pos Wp (pow_pos (pX.trans XY) j))
  have raw (u v e z : ℝ) (hp : 0<e) (pos : ∀ j,0<M u v e z j) :
      let t:=M u v e z
      obs u v e z=(2+2*(t 0/t 1),3+6*(t 1/t 2),4+12*(t 2/t 3)) := by
    intro t
    have sc j : T u v z j=e^j*t j := by
      dsimp only [T,t,M]; rw [div_pow,div_pow]; field_simp
    have zero : t 0=1 := by simp [t,M]
    have h1 : 0<t 1:=pos 1; have h2 : 0<t 2:=pos 2; have h3 : 0<t 3:=pos 3
    dsimp only [obs]; rw [sc 1,sc 2,sc 3,zero]; congr 1
    · field_simp
    · congr 1 <;> field_simp <;> ring
  have f : obs a b r w=obs A B R W ↔ x=X ∧ y=Y ∧ w=W := by
    constructor
    · intro h; rw [raw a b r w pr pm,raw A B R W pR pn] at h
      obtain ⟨c,h⟩:=Prod.mk.inj h; obtain ⟨d,z⟩:=Prod.mk.inj h
      have e : m 0/m 1=n 0/n 1 := by linarith only [c]
      have f : m 1/m 2=n 1/n 2 := by linarith only [d]
      have g : m 2/m 3=n 2/n 3 := by linarith only [z]
      have one : m 1=n 1 := by
        have e:=(div_eq_div_iff (pm 1).ne' (pn 1).ne').mp e
        have mo : m 0=1 := by simp [m,M]
        have no : n 0=1 := by simp [n,M]
        rw [mo,no] at e; linarith
      have two : m 2=n 2 := by
        have f:=(div_eq_div_iff (pm 2).ne' (pn 2).ne').mp f
        rw [←one] at f; exact (mul_left_cancel₀ (pm 1).ne' f).symm
      have three : m 3=n 3 := by
        have g:=(div_eq_div_iff (pm 3).ne' (pn 3).ne').mp g
        rw [←two] at g; exact (mul_left_cancel₀ (pm 2).ne' g).symm
      have sm2 : m 2=(x+y)*m 1-x*y := by dsimp [x,y,m,M]; ring
      have sn2 : n 2=(X+Y)*n 1-X*Y := by dsimp [X,Y,n,M]; ring
      have sm3 : m 3=(x+y)*m 2-x*y*m 1 := by dsimp [x,y,m,M]; ring
      have sn3 : n 3=(X+Y)*n 2-X*Y*n 1 := by dsimp [X,Y,n,M]; ring
      rw [←one,←two] at sn2; rw [←one,←two,←three] at sn3
      have gap : m 2-(m 1)^2=w*(1-w)*(y-x)^2 := by dsimp [m,M,x,y]; ring
      have vz : 0<m 2-(m 1)^2 := by rw [gap]; positivity
      have sum : x+y=X+Y := by
        apply mul_right_cancel₀ vz.ne'; linear_combination (sm2-sn2)*m 1-(sm3-sn3)
      have prod : x*y=X*Y := by rw [sum] at sm2; linarith
      have root : (x-X)*(x-Y)=0 := by linear_combination x*sum-prod
      have l : x=X := by
        rcases mul_eq_zero.mp root with l|l
        · linarith
        · exfalso; linarith
      have u : y=Y := by linarith
      have v : w=W := by
        change (1-w)*x^1+w*y^1=(1-W)*X^1+W*Y^1 at one
        rw [←l,←u] at one; apply mul_right_cancel₀ (sub_pos.mpr xy).ne'
        linear_combination one
      exact ⟨l,u,v⟩
    · rintro ⟨l,u,v⟩; rw [raw a b r w pr pm,raw A B R W pR pn]
      dsimp only [M]; change a/r=A/R at l; change b/r=B/R at u
      rw [l,u,v]
  refine ⟨f,?_⟩; constructor
  · rintro ⟨h,c⟩; obtain ⟨l,u,v⟩:=f.mp h
    have eq : m 1=n 1 := by dsimp only [m,n,M]; change a/r=A/R at l; change b/r=B/R at u; rw [l,u,v]
    have mul1 u v e z (pe : 0<e) : T u v z 1=e*M u v e z 1 := by
      simp only [T,M,pow_one]; field_simp
    dsimp only [cross] at c; rw [mul1 _ _ _ _ pr,mul1 _ _ _ _ pR] at c
    change r*m 1/2=R*n 1/2 at c; rw [←eq] at c
    have scale : r=R := mul_right_cancel₀ (pm 1).ne' (by linarith)
    change a/r=A/R at l; change b/r=B/R at u; rw [←scale] at l u
    exact ⟨(div_left_inj₀ pr.ne').mp l,(div_left_inj₀ pr.ne').mp u,scale,v⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩

end InformationTheory
