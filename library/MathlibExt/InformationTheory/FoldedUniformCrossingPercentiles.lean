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

/-- **Two percentile ties can pin both offsets of folded uniform errors without their heights.**
Two error laws are uniform on translated intervals, measured by absolute error. Their
half-widths in common units are $k>1$ and one. Each interval contains zero in its interior
and has a nonzero center. Write $s,t$ for the distances from zero to the nearer endpoints,
so $0<s<k$ and $0<t<1$; only the magnitudes of the offsets are identifiable. At percentile
$0<u<1$ the two quantiles are $\max(ku,2ku-s)$ and $\max(u,2u-t)$. Prescribe just the
ranks $0<x<y<1$ at which the curves tie, not the error values. Such ties are possible
exactly when $k<2$. They determine both endpoint distances, and the wider sensor has less
absolute error precisely between those ranks and greater error strictly outside them.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178, considers uniform observations.
Proved here: recovery from crossing ranks and the exact interval of reversed quantile order.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem folded_uniform_crossing_percentiles (k x y : ℝ) (wk : 1 < k)
    (band : 0 < x ∧ x < y ∧ y < 1) :
    let Q := fun w s u : ℝ => max (w*u) (2*w*u-s)
    let fits := fun s t : ℝ => s∈Set.Ioo 0 k ∧ t∈Set.Ioo 0 1 ∧
      Q k s x=Q 1 t x ∧ Q k s y=Q 1 t y
    ((∃ s t,fits s t) ↔ k<2) ∧ (∀ s t,fits s t ↔ k<2 ∧ t=(2-k)*x ∧ s=t+2*(k-1)*y) ∧
      ∀ s t,fits s t → ∀ u∈Set.Ioo (0:ℝ) 1,
        (Q k s u<Q 1 t u ↔ x<u ∧ u<y) ∧ (Q k s u=Q 1 t u ↔ u=x ∨ u=y) := by
  intro Q fits; obtain ⟨xp,xy,yu⟩ := band; have yp := xp.trans xy
  have kink s t u (up : 0<u) (e : Q k s u=Q 1 t u) :
      t≤(2-k)*u ∧ 2*(k-1)*u≤s-t ∧ (t=(2-k)*u ∨ 2*(k-1)*u=s-t) := by
    have ku : u<k*u := by nlinarith only [mul_pos (sub_pos.mpr wk) up]
    have above : u<Q 1 t u := by rw [←e]; exact ku.trans_le (le_max_left ..)
    have edge : u≤2*1*u-t := by dsimp only [Q,one_mul] at above; grind
    dsimp only [Q] at e; rw [max_eq_right (show 1*u≤2*1*u-t by linarith)] at e
    have one := (le_max_left ..).trans e.le; have two := (le_max_right ..).trans e.le
    obtain h|h := max_cases (k*u) (2*k*u-s)
    · refine ⟨by linarith only [one],by linarith only [two],Or.inl ?_⟩; linarith only [h.1,e]
    · refine ⟨by linarith only [one],by linarith only [two],Or.inr ?_⟩; linarith only [h.1,e]
  have solve s t : fits s t ↔ k<2 ∧ t=(2-k)*x ∧ s=t+2*(k-1)*y := by
    constructor
    · rintro ⟨_,tp,ex,ey⟩; obtain ⟨lx,rx,cx⟩ := kink _ _ _ xp ex
      obtain ⟨ly,ry,cy⟩ := kink _ _ _ yp ey
      have k2 : k<2 := by
        by_contra! le
        nlinarith only [lx,tp.1,mul_nonpos_of_nonpos_of_nonneg (show 2-k≤0 by linarith) xp.le]
      have tleft := cx.resolve_right (by
        nlinarith only [ry,mul_pos (sub_pos.mpr wk) (sub_pos.mpr xy)])
      have sright := cy.resolve_left (by
        nlinarith only [lx,mul_pos (sub_pos.mpr k2) (sub_pos.mpr xy)])
      exact ⟨k2,tleft,by linarith only [sright]⟩
    · rintro ⟨k2,rfl,rfl⟩; have kp := sub_pos.mpr k2; have bp := sub_pos.mpr wk
      have pt := mul_pos kp xp; have tx := mul_lt_mul_of_pos_right (show 2-k<1 by linarith) xp
      have py := mul_pos bp yp; have slack := mul_pos bp (sub_pos.mpr yu)
      have endgap := mul_pos kp (show 0<1-x by linarith)
      refine ⟨⟨by nlinarith only [pt,py],by nlinarith only [slack,endgap]⟩,
        ⟨pt,by linarith only [tx,xy,yu]⟩,?_,?_⟩ <;> dsimp only [Q,one_mul]
      · rw [max_eq_left (by nlinarith only [mul_pos bp (sub_pos.mpr xy)] :
          2*k*x-((2-k)*x+2*(k-1)*y)≤k*x),max_eq_right (by nlinarith only [tx] : 1*x≤2*1*x-(2-k)*x)]
        ring
      · rw [max_eq_right (by nlinarith only [mul_pos kp (sub_pos.mpr xy)] :
          k*y≤2*k*y-((2-k)*x+2*(k-1)*y)),
        max_eq_right (by nlinarith only [tx,xy] : 1*y≤2*1*y-(2-k)*x)]
        ring
  refine ⟨⟨fun ⟨s,t,h⟩ => ((solve s t).mp h).1,?_⟩,solve,?_⟩
  · intro h; exact ⟨_,_,(solve _ _).mpr ⟨h,rfl,rfl⟩⟩
  · intro s t fit u hu; obtain ⟨k2,et,es⟩ := (solve _ _).mp fit
    have high : u<k*u := by nlinarith only [mul_pos (sub_pos.mpr wk) hu.1]
    constructor
    · dsimp only [Q]; simp only [one_mul,mul_one]
      rw [lt_max_iff,or_iff_right (not_lt.mpr (high.le.trans (le_max_left ..))),
        max_lt_iff]; constructor
      · rintro ⟨l,r⟩; constructor
        · apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr k2.le); nlinarith only [l,et]
        · apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr wk.le); nlinarith only [r,es]
      · rintro ⟨l,r⟩; constructor
        · nlinarith only [mul_pos (sub_pos.mpr k2) (sub_pos.mpr l),et]
        · nlinarith only [mul_pos (sub_pos.mpr wk) (sub_pos.mpr r),es]
    · constructor
      · intro tie; obtain ⟨_,_,h|h⟩ := kink _ _ _ hu.1 tie
        · left; apply mul_left_cancel₀ (sub_ne_zero.mpr k2.ne'); linarith only [et,h]
        · right; apply mul_left_cancel₀ (sub_ne_zero.mpr wk.ne'); nlinarith only [es,h]
      · rintro (rfl|rfl); · exact fit.2.2.1
        exact fit.2.2.2

end InformationTheory
