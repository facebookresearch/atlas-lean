/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set MeasureTheory

/-- **The intrinsic mean of two symmetric error arcs can split away from a central atom.**
On a circle of circumference two, a mass $1-p$ is at zero; the rest has a fair sign
independent of a uniform distance in $[l,h]$, with $0\le l<h<1$ and $0<p\le1$. Minimize mean
squared shortest arc distance. Measured from the risk at zero, the minimum is $\min(0,p(2-l-h-p))$.
Below $p=2-l-h$ only zero minimizes risk. Above it the minimizing absolute displacement is
$p$, and at equality both zero and $p$ minimize. If the boundary exceeds one, no split is
possible. Displacements are absolute, so opposite signs at the antipode represent one point.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334, poses a tail problem for sums of independent
uniform draws. Proved here: the risk and complete minimizer transition for symmetric arcs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem symmetric_arc_mean_splitting (l h p : ℝ) (lh : l < h)
    (hu : h < 1) (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    let s := 1-h; let t := 1-l; let w := t-s; let v := p*(s+t-p)
    let D := fun x : ℝ => x^2-p/w*((max (x-s) 0)^2-(max (x-t) 0)^2)
    (∀ x,D x=x^2-2*p/(h-l)*(∫ u in l..h,max (x+u-1) 0)) ∧
    (∀ x∈Set.Icc (0:ℝ) 1,min 0 v≤D x ∧ (D x=min 0 v ↔
      (p≤s+t ∧ x=0) ∨ (s+t≤p ∧ x=p))) ∧ ∃ x∈Set.Icc (0:ℝ) 1,D x=min 0 v := by
  intro s t w v D
  have sp : 0<s := sub_pos.mpr hu; have st : s<t := by dsimp only [s,t]; linarith only [lh]
  have wp : 0<w := sub_pos.mpr st; have pp := hp.1
  have vl : 0≤v ↔ p≤s+t := by dsimp only [v]; rw [mul_nonneg_iff_of_pos_left pp,sub_nonneg]
  have vr : v≤0 ↔ s+t≤p := by
    dsimp only [v]; constructor
    · intro h; exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h pp)
    · intro h; exact mul_nonpos_of_nonneg_of_nonpos pp.le (sub_nonpos.mpr h)
  have left x (le : x≤s) : D x=x^2 := by
    dsimp only [D]
    rw [max_eq_right (sub_nonpos.mpr le),max_eq_right (sub_nonpos.mpr (le.trans st.le))]; ring
  have right x (le : t≤x) : D x=(x-p)^2+v := by
    dsimp only [D]
    rw [max_eq_left (sub_nonneg.mpr (st.le.trans le)),max_eq_left (sub_nonneg.mpr le)]
    dsimp only [v,w]; field_simp [(sub_pos.mpr st).ne']; ring
  have profile x : D x=x^2-2*p/(h-l)*(∫ u in l..h,max (x+u-1) 0) := by
    let g := fun u : ℝ => max (x+u-1) 0
    have int u v : IntervalIntegrable g volume u v :=
      (by fun_prop : Continuous g).intervalIntegrable _ _
    have zero u v (uv : u≤v) (ve : v≤1-x) : (∫ y in u..v,g y)=0 := by
      have eq : (∫ y in u..v,g y)=∫ _ in u..v,(0:ℝ) := by
        apply intervalIntegral.integral_congr; intro y hy; rw [uIcc_of_le uv] at hy
        exact max_eq_right (by linarith only [hy.2,ve])
      rw [eq]; simp
    have lin u v (uv : u≤v) (eu : 1-x≤u) : (∫ y in u..v,g y)=((x+v-1)^2-(x+u-1)^2)/2 := by
      let F := fun y : ℝ => (x+y-1)^2/2
      have der y (hy : y∈uIcc u v) : HasDerivAt F (g y) y := by
        rw [uIcc_of_le uv] at hy; have eq : g y=x+y-1 := max_eq_left (by linarith only [eu,hy.1])
        rw [eq]
        convert (((((hasDerivAt_id y).const_add x).sub_const 1).pow 2).div_const 2) using 1 <;>
          first | rfl | simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (int _ _)]; dsimp only [F]; ring
    change D x=x^2-2*p/(h-l)*(∫ y in l..h,g y)
    have delta : w=h-l := by dsimp only [w,s,t]; ring
    by_cases atL : x≤s
    · rw [left _ atL,zero _ _ lh.le (by dsimp only [s] at atL; linarith only [atL])]; ring
    by_cases atR : t≤x
    · rw [lin _ _ lh.le (by dsimp only [t] at atR; linarith only [atR])]
      dsimp only [D]; rw [max_eq_left (sub_nonneg.mpr (st.le.trans atR)),
        max_eq_left (sub_nonneg.mpr atR),delta]; dsimp only [s,t]; ring
    have a := lt_of_not_ge atL; have b := lt_of_not_ge atR
    have ul : l≤1-x := by dsimp only [t] at b; linarith only [b]
    have uh : 1-x≤h := by dsimp only [s] at a; linarith only [a]
    rw [←intervalIntegral.integral_add_adjacent_intervals (int l (1-x)) (int (1-x) h),
      zero _ _ ul le_rfl,lin _ _ uh le_rfl]
    dsimp only [D]; rw [max_eq_left (sub_nonneg.mpr a.le),max_eq_right (sub_nonpos.mpr b.le),delta]
    dsimp only [s,t]; ring
  have cert : ∀ x∈Set.Icc (0:ℝ) 1,min 0 v≤D x ∧ (D x=min 0 v ↔ (p≤s+t ∧ x=0) ∨ (s+t≤p ∧ x=p)) := by
    intro x hx; have m0 := min_le_left (0:ℝ) v; have mv := min_le_right (0:ℝ) v
    have equality (e : (p≤s+t ∧ x=0) ∨ (s+t≤p ∧ x=p)) : D x=min 0 v := by
      rcases e with ⟨e,ex⟩|⟨e,ex⟩
      · rw [ex,left _ sp.le,min_eq_left (vl.mpr e)]; ring
      · rw [ex,right _ (by linarith only [sp,e] : t≤p),min_eq_right (vr.mpr e)]; ring
    by_cases a : x≤s
    · rw [left _ a]; refine ⟨m0.trans (sq_nonneg _),⟨?_,?_⟩⟩
      · intro e; have z : x^2=0 := le_antisymm (e.trans_le m0) (sq_nonneg _)
        exact Or.inl ⟨vl.mp (by linarith only [e,z,mv]),sq_eq_zero_iff.mp z⟩
      · intro e; rw [←left _ a]; exact equality e
    by_cases b : t≤x
    · rw [right _ b]; refine ⟨by linarith only [mv,sq_nonneg (x-p)],⟨?_,?_⟩⟩
      · intro e; have z : (x-p)^2=0 := by linarith only [e,mv,sq_nonneg (x-p)]
        exact Or.inr ⟨vr.mp (by linarith only [e,z,m0]),sub_eq_zero.mp (sq_eq_zero_iff.mp z)⟩
      · intro e; rw [←right _ b]; exact equality e
    have ax := lt_of_not_ge a; have xb := lt_of_not_ge b
    have mid : D x=x^2-p/w*(x-s)^2 := by
      dsimp only [D]
      rw [max_eq_left (sub_nonneg.mpr ax.le),max_eq_right (sub_nonpos.mpr xb.le)]; ring
    have strict : min 0 v<D x := by
      by_cases low : p≤w
      · rw [mid]; have ratio := (div_le_one wp).mpr low
        have gain := mul_le_mul_of_nonneg_right ratio (sq_nonneg (x-s))
        nlinarith only [m0,gain,mul_pos sp (by linarith only [ax,sp] : 0<2*x-s)]
      · have ew := sub_pos.mpr (lt_of_not_ge low)
        have chord : w*(D x-min 0 v)=(t-x)*(s^2-min 0 v)+(x-s)*((t-p)^2+v-min 0 v)+
            (p-w)*(x-s)*(t-x) := by rw [mid]; field_simp [wp.ne']; dsimp only [v,w]; ring
        have t₀ : 0≤(t-p)^2+v-min 0 v := by linarith only [mv,sq_nonneg (t-p)]
        have z₀ : 0<s^2-min 0 v := by linarith only [sq_pos_of_pos sp,m0]
        apply sub_pos.mp; apply pos_of_mul_pos_right (a:=w) _ wp.le; rw [chord]
        exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr xb) z₀) (mul_nonneg (sub_nonneg.mpr ax.le) t₀))
          (mul_nonneg (mul_nonneg ew.le (sub_nonneg.mpr ax.le)) (sub_nonneg.mpr xb.le))
    exact ⟨strict.le,⟨fun h => (strict.ne' h).elim,equality⟩⟩
  refine ⟨profile,cert,?_⟩; by_cases e : p≤s+t
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,((cert 0 ⟨le_rfl,zero_le_one⟩).2.mpr (Or.inl ⟨e,rfl⟩))⟩
  · exact ⟨p,⟨pp.le,hp.2⟩,(cert p ⟨pp.le,hp.2⟩).2.mpr (Or.inr ⟨le_of_not_ge e,rfl⟩)⟩

end InformationTheory
