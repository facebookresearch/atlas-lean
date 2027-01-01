/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real

/-- **Two log-likelihood windows classify all compatible Gaussian precision and mean pairs.**
Two winning intervals for the narrower of two Gaussian densities share center $v$.
Their radii are $r>s>0$ at known log-ratio levels $b<c$. Set $d=2(c-b)/(r^2-s^2)$
and assume that the peak log ratio $H=b+dr^2/2$ is positive. For a proposed wide-component
precision $t>0$, the two means are feasible exactly when $t\ge d/(\exp(2H)-1)$. The two
reflected offsets coincide at the bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, introduces the standard Gaussian density. The
family of unequal-variance Gaussian pairs compatible with two likelihood windows is proved here. -/
theorem gaussian_window_pair_fibers (v r s b c : ℝ) (ps : 0 < s) (sr : s < r) (bc : b < c) :
    let d := 2*(c-b)/(r^2-s^2); let H := b+d*r^2/2
    let L := fun t T m n x : ℝ => log (T/t)/2+(t*(x-m)^2-T*(x-n)^2)/2
    let fit := fun t T m n => L t T m n (v-r)=b ∧ L t T m n (v+r)=b ∧ L t T m n (v+s)=c
    0<H → ∀ t>0,let z := (2*H-log ((t+d)/t))*(t+d)/(t*d)
      ((∃ T m n : ℝ,t<T ∧ fit t T m n) ↔ d/(exp (2*H)-1)≤t) ∧
        ∀ T m n : ℝ,t<T → (fit t T m n ↔ T=t+d ∧
          (m-v)^2=z ∧ n=v+t*(m-v)/(t+d)) := by
  intro d H L fit pH t pt z
  have pr := ps.trans sr
  have denom : 0<r^2-s^2 := by nlinarith only [mul_pos (sub_pos.mpr sr) (add_pos pr ps)]
  have pd : 0<d := div_pos (mul_pos (by norm_num) (sub_pos.mpr bc)) denom
  have rel : d*(r^2-s^2)=2*(c-b) := div_mul_cancel₀ _ denom.ne'
  have pT := add_pos pt pd; have ptd := mul_pos pt pd
  have pH' : 0<exp (2*H)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by linarith only [pH]))
  have ok : 0≤z ↔ d/(exp (2*H)-1)≤t := by
    dsimp only [z]; rw [le_div_iff₀ ptd,zero_mul,mul_nonneg_iff_of_pos_right pT,sub_nonneg,
      log_le_iff_le_exp (div_pos pT pt),div_le_iff₀ pt,div_le_iff₀ pH']; constructor <;> intro h <;>
      linarith only [h]
  have vertex m n x (pivot : (t+d)*(n-v)=t*(m-v)) :
      2*(t+d)*L t (t+d) m n x=(t+d)*(log ((t+d)/t)-d*(x-v)^2)+t*d*(m-v)^2 := by
    dsimp only [L]; linear_combination (2*(t+d)*(x-v)-((t+d)*(n-v)+t*(m-v)))*pivot
  have fits T m n (ht : t<T) : fit t T m n ↔ T=t+d ∧ (m-v)^2=z ∧ n=v+t*(m-v)/(t+d) := by
    constructor
    · rintro ⟨left,right,inter⟩; dsimp only [L] at left right inter
      have pivot : T*(n-v)=t*(m-v) := by
        apply mul_left_cancel₀ pr.ne'; linear_combination (right-left)/2
      have gap : T=t+d := by
        apply mul_right_cancel₀ denom.ne'; linear_combination 2*(inter-right)-rel-2*(s-r)*pivot
      subst T; have nval : n=v+t*(m-v)/(t+d) := by
        apply eq_add_of_sub_eq'; apply (eq_div_iff pT.ne').mpr; linarith only [pivot]
      refine ⟨rfl,?_,nval⟩; apply (eq_div_iff ptd.ne').mpr
      have e := vertex m n (v+r) pivot
      change L t (t+d) m n (v+r)=b at right; rw [right] at e
      dsimp only [H]; linear_combination -e
    · rintro ⟨rfl,eq,nval⟩; have e := (eq_div_iff ptd.ne').mp eq
      have pivot : (t+d)*(n-v)=t*(m-v) := by
        rw [nval,add_sub_cancel_left,mul_comm,div_mul_cancel₀ _ pT.ne']
      dsimp only [H] at e; refine ⟨?_,?_,?_⟩
      · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) pT.ne')
        linear_combination vertex m n (v-r) pivot+e
      · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) pT.ne')
        linear_combination vertex m n (v+r) pivot+e
      · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) pT.ne')
        linear_combination vertex m n (v+s) pivot+e+(t+d)*rel
  refine ⟨⟨?_,?_⟩,fits⟩
  · rintro ⟨T,m,n,ht,h⟩; exact ok.mp (((fits T m n ht).mp h).2.1 ▸ sq_nonneg _)
  · intro h; let m := v+sqrt z; let n := v+t*(m-v)/(t+d)
    have lt : t<t+d := by linarith only [pd]
    exact ⟨t+d,m,n,lt,(fits _ _ _ lt).mpr
      ⟨rfl,by simp only [m,add_sub_cancel_left,sq_sqrt (ok.mpr h)],rfl⟩⟩

end MathlibExt.Probability
