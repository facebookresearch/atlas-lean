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

/-- **Removing one rectangular block from a product law leaves squared maximal correlation $pq$.**
Take independent coordinates with marked regions of respective probabilities $p,q\in(0,1)$.
Discard pairs in which both marks occur. For arbitrary scalar scores, specify their two
within-region means and variances on each side. The remaining cross-covariance factors through
the two mean contrasts. Its square is at most $pq$ times the product of the two variances.
For nonconstant marginal scores equality requires zero variance inside each of the four
regions. The two mark indicators attain the bound, with negative correlation.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Theorem 33.12(c), p. 640 (maximal correlation).
Proved here: the sharp block-deletion coefficient and equality conditions for both scores.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem forbidden_block_correlation (p q : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Ioo 0 1) :
    let Z := 1-p*q; let t := p*(1-q)/Z; let u := (1-p)*q/Z
    let C := fun a b c d : ℝ => (1-t-u)*a*c+t*b*c+u*a*d-
      ((1-t)*a+t*b)*((1-u)*c+u*d)
    let V := fun m a b v w : ℝ => (1-m)*(v+a^2)+m*(w+b^2)-((1-m)*a+m*b)^2
    (1-t-u=(1-p)*(1-q)/Z) ∧ (∀ a b c d : ℝ,C a b c d= -t*u*(b-a)*(d-c)) ∧
      C 0 1 0 1<0 ∧ (C 0 1 0 1)^2=p*q*(V t 0 1 0 0)*(V u 0 1 0 0) ∧
      ∀ a b c d v w g h : ℝ,0≤v → 0≤w → 0≤g → 0≤h →
        0<V t a b v w → 0<V u c d g h →
        (C a b c d)^2≤p*q*(V t a b v w)*(V u c d g h) ∧
        ((C a b c d)^2=p*q*(V t a b v w)*(V u c d g h) ↔ v=0 ∧ w=0 ∧ g=0 ∧ h=0) := by
  intro Z t u C V
  have zp : 0<Z := by dsimp only [Z]; nlinarith only [hp.2,mul_lt_mul_of_pos_left hq.2 hp.1]
  have tp : 0<t := div_pos (mul_pos hp.1 (sub_pos.mpr hq.2)) zp
  have up : 0<u := div_pos (mul_pos (sub_pos.mpr hp.2) hq.1) zp
  have t0 : 1-t=(1-p)/Z := by dsimp only [t]; field_simp; dsimp only [Z]; ring
  have u0 : 1-u=(1-q)/Z := by dsimp only [u]; field_simp; dsimp only [Z]; ring
  have tc : 0<1-t := t0 ▸ div_pos (sub_pos.mpr hp.2) zp
  have uc : 0<1-u := u0 ▸ div_pos (sub_pos.mpr hq.2) zp
  have cov a b c d : C a b c d= -t*u*(b-a)*(d-c) := by dsimp only [C]; ring
  let B := fun m a b : ℝ => m*(1-m)*(b-a)^2
  have var m a b v w : V m a b v w=B m a b+((1-m)*v+m*w) := by dsimp only [V,B]; ring
  have exactB a b c d : (C a b c d)^2=p*q*B t a b*B u c d := by
    rw [cov]; dsimp only [B]; rw [t0,u0]; dsimp only [t,u]; ring
  refine ⟨?_,cov,?_,?_,?_⟩
  · dsimp only [t,u]; field_simp; dsimp only [Z]; ring
  · rw [cov]; nlinarith only [mul_pos tp up]
  · rw [exactB,var,var]; ring
  · intro a b c d v w g h hv hw hg hh vx vy
    let L := (1-t)*v+t*w; let R := (1-u)*g+u*h
    have ln : 0≤L := add_nonneg (mul_nonneg tc.le hv) (mul_nonneg tp.le hw)
    have rn : 0≤R := add_nonneg (mul_nonneg uc.le hg) (mul_nonneg up.le hh)
    have x : 0≤B t a b := mul_nonneg (mul_nonneg tp.le tc.le) (sq_nonneg _)
    have y : 0≤B u c d := mul_nonneg (mul_nonneg up.le uc.le) (sq_nonneg _)
    have xl : V t a b v w=B t a b+L := var _ _ _ _ _
    have yr : V u c d g h=B u c d+R := var _ _ _ _ _
    have pp := mul_pos hp.1 hq.1
    have bound := mul_le_mul (show B t a b≤V t a b v w by linarith only [xl,ln])
      (show B u c d≤V u c d g h by linarith only [yr,rn]) y vx.le
    rw [exactB]; rw [mul_assoc (p*q),mul_assoc (p*q),mul_le_mul_iff_right₀ pp,mul_right_inj' pp.ne']
    refine ⟨bound,⟨?_,?_⟩⟩
    · intro eq; have leq : L=0 := by
        by_contra ne; have lt := mul_lt_mul_of_pos_right (show B t a b<V t a b v w by
          linarith only [xl,lt_of_le_of_ne ln (Ne.symm ne)]) vy
        nlinarith only [lt,eq,mul_nonneg x rn,yr,congrArg (fun j : ℝ => B t a b*j) yr]
      have req : R=0 := by
        rw [leq,add_zero] at xl; rw [←xl] at eq
        have e := mul_left_cancel₀ vx.ne' eq; linarith only [yr,e]
      dsimp only [L] at leq; dsimp only [R] at req
      obtain ⟨l₀,l₁⟩ := (add_eq_zero_iff_of_nonneg
        (mul_nonneg tc.le hv) (mul_nonneg tp.le hw)).mp leq
      obtain ⟨r₀,r₁⟩ := (add_eq_zero_iff_of_nonneg
        (mul_nonneg uc.le hg) (mul_nonneg up.le hh)).mp req
      exact ⟨(mul_eq_zero.mp l₀).resolve_left tc.ne',(mul_eq_zero.mp l₁).resolve_left tp.ne',
        (mul_eq_zero.mp r₀).resolve_left uc.ne',(mul_eq_zero.mp r₁).resolve_left up.ne'⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; rw [var,var]; ring

end InformationTheory
