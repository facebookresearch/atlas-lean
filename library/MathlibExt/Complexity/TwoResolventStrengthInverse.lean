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

/-- **Two resolvent readings separate blur strengths precisely across active positive degrees.**
In a known degree basis a filter of strength $t>0$ divides each coordinate of degree $d$
by $1+td$. Observe the same real source at two unknown ordered strengths $t<s$. Two
active coordinates of different positive degrees identify both strengths and the full
source. If there is at least one active positive degree and all active positive degrees equal
one given $d>0$, every proposed first strength $u>0$ has exactly one compatible second
strength and source, given below.
Degree-zero signal is allowed in both cases and need not be removed from the readings.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.38, p. 220, groups the orthogonal components of a
product-space score by degree. Identifiability of two unknown resolvent filters acting on the
same degree coordinates is proved here. -/
theorem two_resolvent_strength_inverse {I : Type*} (d : I → ℕ) (a : I → ℝ) (t s : ℝ)
    (pt : 0 < t) (ts : t < s) (j : I) (dj : 0 < d j) (aj : a j ≠ 0) :
    let Y := fun (u : ℝ) (v : I → ℝ) i => v i/(1+u*d i)
    let fit := fun u v b => 0<u ∧ u<v ∧ Y u b=Y t a ∧ Y v b=Y s a
    let scale := fun u i => Y t a i*(1+u*d i)
    let lift := fun u => s+(u-t)*((1+s*d j)/(1+t*d j))
    ((∀ u v b,fit u v b → u=t ∧ v=s ∧ b=a) ↔ ∃ k,a k≠0 ∧ 0<d k ∧ d k≠d j) ∧
      ((∀ k,a k≠0 → 0<d k → d k=d j) → ∀ u>0,∀ v b,
        fit u v b ↔ v=lift u ∧ b=scale u) := by
  classical
  intro Y fit scale lift; have ps := pt.trans ts
  have den (u : ℝ) (hu : 0<u) i : 0<1+u*(d i:ℝ) := by positivity
  have inv u v b (h : fit u v b) : b=scale u ∧ ∀ i,a i≠0 → 0<d i →
      (v-s)*(1+t*(d i:ℝ))=(u-t)*(1+s*(d i:ℝ)) := by
    obtain ⟨pu,uv,y,z⟩ := h; have pv := pu.trans uv
    have bval : b=scale u := funext fun i => (div_eq_iff (den _ pu i).ne').mp (congrFun y i)
    refine ⟨bval,fun i ai di => ?_⟩; have eq := congrFun z i; rw [bval] at eq
    dsimp only [Y,scale] at eq; field_simp [(den _ pu i).ne',(den _ pv i).ne',(den _ pt i).ne',
      (den _ ps i).ne',ai] at eq
    apply mul_right_cancel₀ (show (d i:ℝ)≠0 by exact_mod_cast di.ne'); linear_combination -eq
  have family (same : ∀ k,a k≠0 → 0<d k → d k=d j) (u : ℝ) (pu : 0<u) v b :
      fit u v b ↔ v=lift u ∧ b=scale u := by
    constructor
    · intro h; have w := inv _ _ _ h; refine ⟨?_,w.1⟩; have e := w.2 j aj dj
      dsimp only [lift]; field_simp [(den _ pt j).ne']; linarith only [e]
    · rintro ⟨rfl,rfl⟩; have diff : (lift u-u)*(1+t*(d j:ℝ))=(s-t)*(1+u*d j) := by
        dsimp only [lift]; field_simp [(den _ pt j).ne']; ring
      have uv : u<lift u := sub_pos.mp (pos_of_mul_pos_left (diff ▸ mul_pos (sub_pos.mpr ts)
        (den _ pu j)) (den _ pt j).le)
      refine ⟨pu,uv,funext fun i => ?_,funext fun i => ?_⟩
      · dsimp only [scale,Y]; field_simp [(den _ pu i).ne',(den _ pt i).ne']
      · by_cases ai : a i=0; · simp [scale,Y,ai]
        by_cases dz : d i=0; · simp [scale,Y,dz]
        have eq := same i ai (Nat.pos_of_ne_zero dz); dsimp only [scale,Y]; rw [eq]
        have ratios : (1+u*(d j:ℝ))*(1+s*d j)=(1+t*d j)*(1+lift u*d j) := by
          linear_combination -(d j:ℝ)*diff
        apply (div_eq_div_iff (den _ (pu.trans uv) j).ne' (den _ ps j).ne').mpr
        rw [mul_assoc,ratios,←mul_assoc,div_mul_cancel₀ _ (den _ pt j).ne']
  refine ⟨⟨?_,?_⟩,family⟩
  · intro uniq; by_contra! no
    have same k (ak : a k≠0) (dk : 0<d k) : d k=d j := no k ak dk
    have pu : 0<t+1 := by linarith
    have hit := uniq _ _ _ ((family same _ pu _ _).mpr ⟨rfl,rfl⟩); linarith only [hit.1]
  · rintro ⟨k,ak,dk,ne⟩ u v b h; obtain ⟨sc,eq⟩ := inv _ _ _ h
    have ej := eq j aj dj; have ek := eq k ak dk
    have dn : ((d k:ℝ)-(d j:ℝ))≠0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    have sl : (v-s)*t=(u-t)*s := by apply mul_right_cancel₀ dn; linear_combination ek-ej
    have h0 : v-s=u-t := by linear_combination ej-(d j:ℝ)*sl
    have ut : u=t := sub_eq_zero.mp ((mul_eq_zero.mp (show (u-t)*(s-t)=0 by
      linear_combination -sl+t*h0)).resolve_right (sub_pos.mpr ts).ne')
    have vs : v=s := by linarith only [ut,h0]
    refine ⟨ut,vs,?_⟩; rw [sc,ut]; funext i
    dsimp only [scale,Y]; field_simp [(den _ pt i).ne']

end MathlibExt.Probability
