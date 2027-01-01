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
open Real Set

/-- **A shared blank changes the robust budget for a blank-corrected ratio.**
A ratio of two blank-corrected means is known only to lie between $l$ and $1-l$, with
$0<l<1/2$. Normalize the denominator to one. For independent numerator, denominator and
blank readings whose variances at positive budget fractions $x+y+z=1$ are $a^2/x$,
$b^2/y$, $c^2/z$, respectively ($a,b,c>0$), the delta method gives the
linearized variance $a^2/x+b^2t^2/y+c^2(1-t)^2/z$ at ratio $t$. Suppose $bl<c(1-l)$
and $cl<b(1-l)$. Write $H=\sqrt{(b^2+c^2)[l^2+(1-l)^2]}$. Exactly one split keeps the
variance at most $(a+H)^2$ throughout the interval: give the numerator $a/(a+H)$ and share
the rest between denominator and blank in proportion to $b^2,c^2$. The ceiling is attained
at both ratio endpoints.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, asks about squared-error estimation in a fixed design.
Proved here: the minimax three-way split for the specified linearized ratio uncertainty.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shared_blank_ratio_endpoint_budget (a b c l : ℝ) (ap : 0 < a) (bp : 0 < b)
    (cp : 0 < c) (lp : 0 < l) (lh : l < 1 / 2) (bc : b * l < c * (1 - l))
    (cb : c * l < b * (1 - l)) :
    let u := 1-l; let S := b^2+c^2; let h := sqrt ((l^2+u^2)/S)
    let B := h*b^2; let C := h*c^2; let K := a+B+C
    let V := fun x y z t : ℝ => a^2/x+b^2*t^2/y+c^2*(1-t)^2/z
    let X := a/K; let Y := B/K; let Z := C/K
    X+Y+Z=1 ∧ V X Y Z l=K^2 ∧ V X Y Z u=K^2 ∧
      ∀ x y z : ℝ,0<x → 0<y → 0<z → x+y+z=1 →
        ((∀ t∈Icc l u,V x y z t≤K^2) ↔ x=X ∧ y=Y ∧ z=Z) := by
  intro u S h B C K V X Y Z
  have lu : l<u := by dsimp only [u]; linarith only [lh]
  have up := lp.trans lu; have sp : 0<S := add_pos (sq_pos_of_pos bp) (sq_pos_of_pos cp)
  have hp : 0<h := sqrt_pos.mpr (div_pos (add_pos (sq_pos_of_pos lp) (sq_pos_of_pos up)) sp)
  have h2 : h^2*S=l^2+u^2 := (eq_div_iff sp.ne').mp (sq_sqrt (by positivity))
  have Bp : 0<B := mul_pos hp (sq_pos_of_pos bp); have Cp : 0<C := mul_pos hp (sq_pos_of_pos cp)
  have kp : 0<K := add_pos (add_pos ap Bp) Cp
  have fit t : (V X Y Z t-K^2)*h=2*K*(t-l)*(t-u) := by
    dsimp only [V,X,Y,Z,B,C]; field_simp; dsimp only [K,B,C,S,u] at h2 ⊢
    linear_combination -h2
  have ends t (e : t=l ∨ t=u) : V X Y Z t=K^2 := by
    rcases e with rfl|rfl <;> apply sub_eq_zero.mp <;> apply (mul_right_cancel₀ hp.ne') <;>
      rw [zero_mul,fit,sub_self] <;> ring
  refine ⟨?_,ends l (Or.inl rfl),ends u (Or.inr rfl),?_⟩
  · dsimp only [X,Y,Z]; field_simp; dsimp only [K]
  · intro x y z xp yp zp sum; constructor
    · intro all; let w := ((b*u)^2-(c*l)^2)/(S*(u^2-l^2))
      have diff : 0<u^2-l^2 := sub_pos.mpr ((sq_lt_sq₀ lp.le up.le).mpr lu)
      have wpos : 0<w := div_pos (sub_pos.mpr ((sq_lt_sq₀ (mul_pos cp lp).le
        (mul_pos bp up).le).mpr cb)) (mul_pos sp diff)
      have wu : w<1 := by apply (div_lt_one (mul_pos sp diff)).mpr; dsimp only [S]
                          nlinarith only [(sq_lt_sq₀ (mul_pos bp lp).le (mul_pos cp up).le).mpr bc]
      have wr : w*(S*(u^2-l^2))=(b*u)^2-(c*l)^2 := div_mul_cancel₀ _ (mul_pos sp diff).ne'
      have m₁ : (1-w)*l^2+w*u^2=h^2*b^2 := by
        apply (mul_right_cancel₀ sp.ne'); dsimp only [S] at wr h2 ⊢; linear_combination wr-b^2*h2
      have m₂ : (1-w)*u^2+w*l^2=h^2*c^2 := by dsimp only [S] at h2; linarith only [m₁,h2]
      have ave : (1-w)*V x y z l+w*V x y z u=a^2/x+B^2/y+C^2/z := by
        dsimp only [V,B,C]; rw [show 1-l=u from rfl,show 1-u=l by dsimp only [u]; ring]
        linear_combination b^2/y*m₁+c^2/z*m₂
      have le : a^2/x+B^2/y+C^2/z≤K^2 := by
        rw [←ave]
        nlinarith only [mul_le_mul_of_nonneg_left (all l ⟨le_rfl,lu.le⟩) (sub_nonneg.mpr wu.le),
          mul_le_mul_of_nonneg_left (all u ⟨lu.le,le_rfl⟩) wpos.le]
      have gap : a^2/x+B^2/y+C^2/z-K^2=(a-K*x)^2/x+(B-K*y)^2/y+(C-K*z)^2/z := by
        dsimp only [K]; field_simp; linear_combination -x*y*z*(a+B+C)^2*sum
      have e₁ := div_nonneg (sq_nonneg (a-K*x)) xp.le
      have e₂ := div_nonneg (sq_nonneg (B-K*y)) yp.le
      have e₃ := div_nonneg (sq_nonneg (C-K*z)) zp.le
      have pin d p (pp : 0<p) (j : (d-K*p)^2/p=0) : p=d/K := by
        have z := sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp j).resolve_right pp.ne'))
        apply (eq_div_iff kp.ne').mpr; linarith only [z]
      exact ⟨pin _ _ xp (by linarith only [le,gap,e₁,e₂,e₃]),
        pin _ _ yp (by linarith only [le,gap,e₁,e₂,e₃]),
        pin _ _ zp (by linarith only [le,gap,e₁,e₂,e₃])⟩
    · rintro ⟨rfl,rfl,rfl⟩ t ti; apply sub_nonpos.mp; apply nonpos_of_mul_nonpos_left _ hp
      rw [fit]; exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by positivity) (sub_nonneg.mpr ti.1)) (sub_nonpos.mpr ti.2)

end InformationTheory
