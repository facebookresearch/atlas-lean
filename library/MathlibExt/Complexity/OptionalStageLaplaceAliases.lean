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

/-- **Three discount readings identify the possible orders of an optional exponential stage.**
In each model take independent exponential waits of positive means $x,y$ and an
independent skip coin. The first wait is compulsory. Skip the second with probability
$p$, so its Laplace factor is $p+(1-p)/(1+sy)$ at discount $s$. Suppose $0<p<1$ and
$py\ne x$, excluding cancellation of a denominator factor. Read the transform at
discounts one, two and three. Any competing positive means and interior skip probability
must give the identical parameters or swap the means and change the skip probability
to $py/x$. Both alternatives reproduce all discounts algebraically, but the swap is
admissible exactly when $py<x$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces a probability law for each factor of
a product space. The classification for an independent optional second exponential stage is
proved here. -/
theorem optional_stage_laplace_aliases (x y p X Y P : ℝ) (px : 0 < x) (py : 0 < y)
    (pX : 0 < X) (pY : 0 < Y) (skip : p ∈ Set.Ioo (0 : ℝ) 1) (regular : p * y ≠ x) :
    let L := fun x y p s : ℝ => (1/(1+s*x))*(p+(1-p)/(1+s*y))
    ((L x y p 1=L X Y P 1 ∧ L x y p 2=L X Y P 2 ∧ L x y p 3=L X Y P 3) ↔
      (X=x ∧ Y=y ∧ P=p) ∨ (X=y ∧ Y=x ∧ P=p*y/x)) ∧
      (∀ s≥0,L x y p s=L y x (p*y/x) s) := by
  intro L
  have form a b q s (pa : 0<a) (pb : 0<b) (ps : 0≤s) :
      L a b q s=(1+s*(q*b))/(1+s*(a+b)+s^2*(a*b)) := by
    have ax : 0<1+s*a := by nlinarith only [mul_nonneg ps pa.le]
    have bx : 0<1+s*b := by nlinarith only [mul_nonneg ps pb.le]
    dsimp only [L]; rw [show 1+s*(a+b)+s^2*(a*b)=(1+s*a)*(1+s*b) by ring]
    field_simp [ax.ne',bx.ne']; ring
  have flip s (ps : 0≤s) : L x y p s=L y x (p*y/x) s := by
    rw [form _ _ _ _ px py ps,form _ _ _ _ py px ps,add_comm y x,mul_comm y x,
      div_mul_cancel₀ _ px.ne']
  refine ⟨⟨?_,?_⟩,flip⟩
  · rintro ⟨one,two,three⟩
    let a := x+y; let b := x*y; let c := p*y
    let A := X+Y; let B := X*Y; let C := P*Y
    let d := A+c-a-C; let e := B+c*A-b-C*a; let f := c*B-C*b
    have calc' s (ps : 0≤s) (eq : L x y p s=L X Y P s) : s*d+s^2*e+s^3*f=0 := by
      rw [form _ _ _ _ px py ps,form _ _ _ _ pX pY ps] at eq
      have n a b (pa : 0<a) (pb : 0<b) : 0<1+s*(a+b)+s^2*(a*b) := by positivity
      have z := (div_eq_div_iff (n _ _ px py).ne' (n _ _ pX pY).ne').mp eq
      dsimp only [d,e,f,a,b,c,A,B,C]; linear_combination z
    have u := calc' 1 (by norm_num) one; have v := calc' 2 (by norm_num) two
    have w := calc' 3 (by norm_num) three
    have hd : d=0 := by linarith only [u,v,w]
    have he : e=0 := by linarith only [u,v,w]
    have hf : f=0 := by linarith only [u,v,w]
    dsimp only [d,e,f] at hd he hf
    have z : (C-c)*(c-x)*(c-y)=0 := by
      dsimp only [a,b] at hd he hf; linear_combination -hf+c*he-c^2*hd
    have right : c≠y := by dsimp only [c]; exact ne_of_lt (mul_lt_of_lt_one_left py skip.2)
    have k := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr right)
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr regular))
    rw [eq] at hd he; have sum : X+Y=x+y := by linarith only [hd]
    have prod : X*Y=x*y := by dsimp only [A,a] at he; rw [sum] at he; linear_combination he
    have roots : (X-x)*(X-y)=0 := by linear_combination X*sum-prod
    rcases mul_eq_zero.mp roots with l|l
    · have hx := sub_eq_zero.mp l; have hy : Y=y := by linarith only [hx,sum]
      refine Or.inl ⟨hx,hy,mul_right_cancel₀ py.ne' ?_⟩; dsimp only [C,c] at eq; rwa [hy] at eq
    · have hx := sub_eq_zero.mp l; have hy : Y=x := by linarith only [hx,sum]
      refine Or.inr ⟨hx,hy,(eq_div_iff px.ne').mpr ?_⟩; dsimp only [C,c] at eq; rwa [hy] at eq
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨flip _ (by norm_num),flip _ (by norm_num),flip _ (by norm_num)⟩

end MathlibExt.Probability
