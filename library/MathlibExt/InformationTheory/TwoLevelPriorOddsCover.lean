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

/-- **Two stored prior corrections have a unique minimax spacing in posterior probability.**
Write $x$ for the square root of the true prior odds in reference units. A positive feature
likelihood ratio $r$ gives posterior $x^2r/(1+x^2r)$. Before seeing $r$, choose one of two
stored corrections according to $x$. Suppose $1\le x\le k^4$ with $k>1$, and both stored
values are in that interval. The least uniform absolute posterior error is $(k-1)/(k+1)$.
In increasing order the unique optimal corrections in these units are $k,k^3$. For a
single pair $x,y$ the worst error is $|x-y|/(x+y)$, attained at $r=1/(xy)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.11, p. 331, relates binary posterior odds and likelihood
ratios under a balanced prior. Proved here: the two-level cover under prior shift.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_level_prior_odds_cover (k : ℝ) (hk : 1 < k) :
    let P := fun x r : ℝ => x^2*r/(1+x^2*r); let D := fun x y : ℝ => |x-y|/(x+y)
    let e := (k-1)/(k+1); let I := Set.Icc (1:ℝ) (k^4)
    let safe := fun a b c : ℝ => ∀ x∈I,∃ y,y∈({a,b}:Set ℝ) ∧ ∀ r>0,|P x r-P y r|≤c
    (∀ x>0,∀ y>0,(∀ r>0,|P x r-P y r|≤D x y) ∧ |P x (1/(x*y))-P y (1/(x*y))|=D x y) ∧
      safe k (k^3) e ∧ ∀ a∈I,∀ b∈I,a≤b → ∀ c,safe a b c → e≤c ∧ (c=e → a=k ∧ b=k^3) := by
  intro P D e I safe; have kp := zero_lt_one.trans hk
  have once x (xp : 0<x) y (yp : 0<y) r (rp : 0<r) :
      D x y-|P x r-P y r|=|x-y| * (1-x*y*r)^2/((x+y)*(1+x^2*r)*(1+y^2*r)) := by
    have dx : P x r-P y r=(x-y)*((x+y)*r/((1+x^2*r)*(1+y^2*r))) := by
      dsimp only [P]; field_simp; ring
    rw [dx,abs_mul,abs_of_pos (by positivity : 0<(x+y)*r/((1+x^2*r)*(1+y^2*r)))]
    dsimp only [D]; field_simp; ring
  have pair x (xp : 0<x) y (yp : 0<y) :
      (∀ r>0,|P x r-P y r|≤D x y) ∧ |P x (1/(x*y))-P y (1/(x*y))|=D x y := by
    constructor
    · intro r rp; apply sub_nonneg.mp; rw [once x xp y yp r rp]; positivity
    · have z := once x xp y yp (1/(x*y)) (by positivity)
      rw [show 1-x*y*(1/(x*y))=0 by field_simp; ring] at z
      simp only [zero_pow (by decide : 2≠0),mul_zero,zero_div] at z
      exact (sub_eq_zero.mp z).symm
  have bound x (xp : 0<x) y (yp : 0<y) : D x y≤e ↔ y≤k*x ∧ x≤k*y := by
    dsimp only [D,e]; rw [div_le_div_iff₀ (add_pos xp yp) (by positivity)]
    by_cases h : x≤y
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; constructor
      · intro z; exact ⟨by linarith only [z],h.trans (le_mul_of_one_le_left yp.le hk.le)⟩
      · rintro ⟨z,_⟩; linarith only [z]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; constructor
      · intro z
        exact ⟨(le_of_not_ge h).trans (le_mul_of_one_le_left xp.le hk.le),by linarith only [z]⟩
      · rintro ⟨_,z⟩; linarith only [z]
  have k₂ : 1≤k^2 := one_le_pow₀ hk.le; have k₄ : 1≤k^4 := one_le_pow₀ hk.le
  have cover : safe k (k^3) e := by
    intro x hx; have xp := zero_lt_one.trans_le hx.1; by_cases mid : x≤k^2
    · refine ⟨k,by simp,fun r rp => ((pair _ xp _ kp).1 _ rp).trans ((bound _ xp _ kp).2 ⟨?_,?_⟩)⟩
      · nlinarith only [mul_le_mul_of_nonneg_left hx.1 kp.le]
      · linarith only [mid]
    · have top : 0<k^3 := pow_pos kp _
      refine ⟨k^3,by simp,fun r rp => ((pair _ xp _ top).1 _ rp).trans
        ((bound _ xp _ top).2 ⟨?_,?_⟩)⟩
      · nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge mid) kp.le]
      · linarith only [hx.2]
  refine ⟨pair,cover,?_⟩; intro a ha b hb ab c good
  have ap := zero_lt_one.trans_le ha.1; have bp := zero_lt_one.trans_le hb.1
  have hit x (hx : x∈I) : D x a≤c ∨ D x b≤c := by
    obtain ⟨y,o,h⟩ := good x hx; have xp := zero_lt_one.trans_le hx.1
    rcases (show y=a ∨ y=b by simpa using o) with rfl|rfl
    · exact Or.inl ((pair _ xp _ ap).2 ▸ h _ (by positivity))
    · exact Or.inr ((pair _ xp _ bp).2 ▸ h _ (by positivity))
  have unique (ce : c≤e) : a=k ∧ b=k^3 := by
    have ends x (hx : x∈I) : (a≤k*x ∧ x≤k*a) ∨ (b≤k*x ∧ x≤k*b) := by
      rcases hit _ hx with z|z
      · exact Or.inl ((bound _ (zero_lt_one.trans_le hx.1) _ ap).mp (z.trans ce))
      · exact Or.inr ((bound _ (zero_lt_one.trans_le hx.1) _ bp).mp (z.trans ce))
    have al : a≤k := by rcases ends 1 ⟨le_rfl,k₄⟩ with z|z <;> linarith only [ab,z.1]
    have bh : k^3≤b := by
      rcases ends (k^4) ⟨k₄,le_rfl⟩ with z|z <;>
        apply (mul_le_mul_iff_right₀ kp).mp <;>
        nlinarith only [z.2,mul_le_mul_of_nonneg_left ab kp.le]
    have overlap : b≤k^2*a := by
      by_contra! g; let x := (k*a+b/k)/2
      have gap : k*a<b/k := (lt_div_iff₀ kp).mpr (by linarith only [g])
      have lx : k*a<x := by dsimp only [x]; linarith only [gap]
      have xu : x<b/k := by dsimp only [x]; linarith only [gap]
      have ix : x∈I := ⟨ha.1.trans ((le_mul_of_one_le_left ap.le hk.le).trans lx.le),
        xu.le.trans ((div_le_self bp.le hk.le).trans hb.2)⟩
      rcases ends _ ix with z|z
      · exact lx.not_ge z.2
      · have r := (lt_div_iff₀ kp).mp xu; linarith only [r,z.1]
    have high := mul_le_mul_of_nonneg_left al (sq_nonneg k)
    have eqb : b=k^3 := le_antisymm (by linarith only [overlap,high]) bh
    refine ⟨le_antisymm al ((mul_le_mul_iff_right₀ (sq_pos_of_pos kp)).mp
      (by linarith only [eqb,overlap])),eqb⟩
  refine ⟨?_,fun eq => unique eq.le⟩
  by_contra! low; obtain ⟨ea,eb⟩ := unique low.le
  have z := hit 1 ⟨le_rfl,k₄⟩; rw [ea,eb] at z; rcases z with z|z
  · dsimp only [D,e] at z low
    rw [abs_of_nonpos (sub_nonpos.mpr hk.le)] at z
    rw [add_comm 1 k,neg_sub] at z; exact low.not_ge z
  · have k₃ : k≤k^3 := by nlinarith only [mul_le_mul_of_nonneg_left k₂ kp.le]
    dsimp only [D,e] at z low
    rw [abs_of_nonpos (sub_nonpos.mpr (hk.le.trans k₃)),div_le_iff₀ (by positivity)] at z
    rw [lt_div_iff₀ (by positivity)] at low
    nlinarith only [mul_lt_mul_of_pos_right low (by positivity : 0<1+k^3),
      mul_le_mul_of_nonneg_right z (by positivity : 0≤k+1),k₃]

end InformationTheory
