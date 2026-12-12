/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

namespace InformationTheory
open Set MeasureTheory Real

/-- **A minimax interpolated boundary balances two directional prototype errors.**
Suppose the nearest training locations on opposite sides of a boundary have independent
exponential gaps. In a convex interpolation, let $u,v>0$ be the scaled mean gaps on the
left and right, so $au+bv=1$ for exponential rates $a,b>0$. Each directional mean error
is a tail integral. For $p,q>0$, with squared price factors $p^2,q^2$ the larger weighted
value is uniquely minimized when $pu=qv$. This gives an explicit design and error level even when
both intensities and both mistake prices differ.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential observations).
Proved here: the two directional integrals and the unique balanced minimax interpolation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_sided_prototype_error_balance (a b p q : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) :
    let tail := fun u v z : ℝ => ∫ x in Ioi (0:ℝ), (1/v)*exp (-x/v)*exp (-(x+z)/u)
    let M := fun u v : ℝ => ∫ z in Ioi (0:ℝ), tail u v z
    let D := a*q+b*p; let U := q/D; let V := p/D
    let risk := fun u v => max (p^2*M u v) (q^2*M v u)
    (∀ u>0,∀ v>0,∀ z,tail u v z=u/(u+v)*exp (-z/u)) ∧
      (∀ u>0,∀ v>0,M u v=u^2/(u+v)) ∧ a*U+b*V=1 ∧
      risk U V=(p*q)^2/(D*(p+q)) ∧ ∀ u>0,∀ v>0,a*u+b*v=1 →
        risk U V≤risk u v ∧ (risk U V=risk u v ↔ u=U ∧ v=V) := by
  intro tail M D U V risk
  have tailEq u (up : 0<u) v (vp : 0<v) z : tail u v z=u/(u+v)*exp (-z/u) := by
    have row x : (1/v)*exp (-x/v)*exp (-(x+z)/u)=
        (1/v*exp (-z/u))*exp ((-(1/v+1/u))*x) := by
      rw [mul_assoc,mul_assoc,←exp_add,←exp_add]; congr 2; ring
    dsimp only [tail]; simp_rw [row]
    rw [integral_const_mul,integral_exp_mul_Ioi (a:= -(1/v+1/u)) (neg_lt_zero.mpr (by positivity))]
    simp only [mul_zero,exp_zero,neg_div_neg_eq]; field_simp [(add_pos up vp).ne']
  have mean u (up : 0<u) v (vp : 0<v) : M u v=u^2/(u+v) := by
    dsimp only [M]; simp_rw [tailEq u up v vp]
    have row : (fun z : ℝ => exp (-z/u))=(fun z : ℝ => exp ((-1/u)*z)) := by
      funext z; congr 1; ring
    rw [integral_const_mul,row,integral_exp_mul_Ioi (a:= -1/u) (by
      exact div_neg_of_neg_of_pos (by norm_num) up)]
    simp only [mul_zero,exp_zero]; field_simp
  have dp : 0<D := add_pos (mul_pos ha hq) (mul_pos hb hp)
  have up : 0<U := div_pos hq dp
  have vp : 0<V := div_pos hp dp
  have budget : a*U+b*V=1 := by dsimp only [U,V]; field_simp; dsimp only [D]
  have tie : p^2*M U V=q^2*M V U := by
    rw [mean U up V vp,mean V vp U up,add_comm V U]; dsimp only [U,V]; ring
  have value : risk U V=(p*q)^2/(D*(p+q)) := by
    dsimp only [risk]; rw [max_eq_left tie.ge,mean U up V vp]; dsimp only [U,V]; field_simp; ring
  have grow (x X y Y : ℝ) (xp : 0<x) (yp : 0<y) (yp' : 0<Y) (lt : x<X) (le : Y≤y) :
      x^2/(x+y)<X^2/(X+Y) := by
    have Xp := xp.trans lt; rw [div_lt_div_iff₀ (add_pos xp yp) (add_pos Xp yp')]
    nlinarith only [mul_pos (mul_pos xp Xp) (sub_pos.mpr lt),
      mul_pos yp (sub_pos.mpr ((sq_lt_sq₀ xp.le Xp.le).mpr lt)),
      mul_nonneg (sq_nonneg x) (sub_nonneg.mpr le)]
  refine ⟨tailEq,mean,budget,value,?_⟩; intro u hu v hv eq
  rcases lt_trichotomy U u with l|e|r
  · have vv : v<V := by nlinarith only [budget,eq,mul_lt_mul_of_pos_left l ha,hb]
    have diff := mul_lt_mul_of_pos_left (grow U u V v up vp hv l vv.le) (sq_pos_of_pos hp)
    have lt : risk U V<risk u v := by
      dsimp only [risk]; rw [max_eq_left tie.ge,mean U up V vp,mean u hu v hv]
      exact diff.trans_le (le_max_left _ _)
    exact ⟨lt.le,iff_of_false lt.ne (fun z => l.ne z.1.symm)⟩
  · have vv : v=V := by rw [e] at budget; nlinarith only [eq,budget,hb]
    rw [←e,vv]; simp
  · have vv : V<v := by nlinarith only [budget,eq,mul_lt_mul_of_pos_left r ha,hb]
    have diff := mul_lt_mul_of_pos_left (grow V v U u vp up hu vv r.le) (sq_pos_of_pos hq)
    have lt : risk U V<risk u v := by
      dsimp only [risk]; rw [max_eq_right tie.le,mean V vp U up,mean v hv u hu]
      exact diff.trans_le (le_max_right _ _)
    exact ⟨lt.le,iff_of_false lt.ne (fun z => r.ne z.1)⟩

end InformationTheory
