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

/-- **Even and odd conditioning give opposite covariance signs when no nuisance bit is fair.**
Take two nondegenerate bits and finitely many nuisance bits, all mutually independent. For the
first pair conditioned on the parity of the whole block, the even and odd covariances
have opposite signs unless both vanish. Their numerators before division by the squared
parity mass are opposite and equal in magnitude to the two Bernoulli variances times
the absolute product of the nuisance-bit biases. Both covariances vanish exactly when
at least one nuisance bit is fair. An empty nuisance list is allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 362 (binary parity checks).
Proved here: the two posterior covariances and their exact sign and zero criteria.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem parity_posterior_dependence (p q : ℝ) (noise : List ℝ)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hn : ∀ r ∈ noise, r ∈ Set.Icc 0 1) :
    let E := noise.foldr (fun r e => (1-r)*e+r*(1-e)) 1
    let k := (noise.map (fun r => 1-2*r)).prod
    let cell := fun (u : ℝ) (a b : Bool) => (if a then p else 1-p)*(if b then q else 1-q)*
      (if a=b then u else 1-u)
    let Z := fun u => cell u false false+cell u false true+cell u true false+cell u true true
    let C := fun u => cell u true true/Z u-
      ((cell u true false+cell u true true)/Z u)*((cell u false true+cell u true true)/Z u)
    E=(1+k)/2 ∧ C E=p*(1-p)*q*(1-q)*k/(Z E)^2 ∧
      C (1-E)= -(p*(1-p)*q*(1-q)*k)/(Z (1-E))^2 ∧
      (C E=0 ↔ (1/2:ℝ)∈noise) ∧ ((1/2:ℝ)∉noise → C E*C (1-E)<0) := by
  intro E k cell Z C
  have even (l : List ℝ) : l.foldr (fun r e => (1-r)*e+r*(1-e)) 1=
      (1+(l.map (fun r => 1-2*r)).prod)/2 := by
    induction l with
    | nil => norm_num
    | cons x xs ih => simp only [List.foldr_cons,List.map_cons,List.prod_cons,ih]; ring
  have bounded (l : List ℝ) (h : ∀ x∈l,x∈Set.Icc (0:ℝ) 1) :
      l.foldr (fun r e => (1-r)*e+r*(1-e)) 1 ∈ Set.Icc (0:ℝ) 1 := by
    induction l with
    | nil => norm_num [Set.mem_Icc]
    | cons x xs ih =>
      have a := h x List.mem_cons_self; have b := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.foldr_cons]; constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr a.2) b.1) (mul_nonneg a.1 (sub_nonneg.mpr b.2))
      · nlinarith only [mul_nonneg a.1 b.1,mul_nonneg (sub_nonneg.mpr a.2) (sub_nonneg.mpr b.2)]
  have e : E=(1+k)/2 := even noise
  have range : E∈Set.Icc (0:ℝ) 1 := bounded noise hn
  have pos u (hu : u∈Set.Icc (0:ℝ) 1) : 0<Z u := by
    dsimp only [Z,cell]; simp only [ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]
    have a := sub_pos.mpr hp.2; have b := sub_pos.mpr hq.2; have c := hp.1; have d := hq.1
    have uu := hu.1; have vv := sub_nonneg.mpr hu.2
    rcases eq_or_lt_of_le uu with z|yes
    · rw [←z]; positivity
    · positivity
  have val u (hu : u∈Set.Icc (0:ℝ) 1) : C u=p*(1-p)*q*(1-q)*(2*u-1)/(Z u)^2 := by
    dsimp only [C]; field_simp [(pos u hu).ne']; dsimp only [Z,cell]; simp; ring
  have odds : 1-E∈Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr range.2,sub_le_self _ range.1⟩
  have c₁ := val E range; rw [show 2*E-1=k by linarith only [e]] at c₁
  have c₂ := val (1-E) odds; rw [show 2*(1-E)-1= -k by linarith only [e],mul_neg] at c₂
  have z : k=0 ↔ (1/2:ℝ)∈noise := by
    dsimp only [k]; rw [List.prod_eq_zero_iff,List.mem_map]; constructor
    · rintro ⟨x,h,eq⟩
      have v : x=1/2 := by linarith only [eq]
      simpa only [v] using h
    · intro h; exact ⟨1/2,h,by norm_num⟩
  have scale := mul_pos (mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) hq.1) (sub_pos.mpr hq.2)
  refine ⟨e,c₁,c₂,?_,?_⟩
  · rw [c₁,div_eq_zero_iff,or_iff_left (pow_ne_zero _ (pos E range).ne'),mul_eq_zero,
      or_iff_right scale.ne',z]
  · intro nx; have kn : k≠0 := fun h => nx (z.mp h)
    rw [c₁,c₂,div_mul_div_comm]; exact div_neg_of_neg_of_pos
      (by nlinarith only [sq_pos_of_ne_zero (mul_ne_zero scale.ne' kn)])
      (mul_pos (sq_pos_of_pos (pos E range)) (sq_pos_of_pos (pos (1-E) odds)))

end InformationTheory
