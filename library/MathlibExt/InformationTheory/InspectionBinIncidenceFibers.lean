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
open Real Set MeasureTheory intervalIntegral

/-- **Two binned current-status rates give a sharp feasibility test for the midpoint incidence.**
The event time lies in $(0,2]$, with CDF starting at zero and $K$-Lipschitz on $[0,2]$
for $K>0$. Choose one of the two successive unit bins independently of the event time,
then draw an independent uniform inspection time in that bin. Keep the bin label but not
the time. Write $A,B$ for the respective positive fractions. A proposed midpoint mass
$0<z<1$ satisfies
$z<K$ and $1-z<K$. Put $h(m)=m^2/(2K)$. It fits exactly when $A$ lies between $h(z)$ and
$z-h(z)$, and $B-z$ between $h(1-z)$ and $1-z-h(1-z)$, with endpoints included. These are
simultaneous bounds: a single cumulative law realizes each pair of readings that passes.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.17, p. 668, poses current-status sampling with bounded density.
Proved here: the sharp identification test when inspection times are retained only by bin.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem inspection_bin_incidence_fibers (K z A B : ℝ) (kp : 0 < K) (zi : z ∈ Ioo (0 : ℝ) 1)
    (cap : max z (1 - z) < K) :
    let shape := fun m (F : ℝ → ℝ) => Continuous F ∧ F 0=0 ∧ F 1=m ∧
      ∀ s t : ℝ,s≤t → 0≤F t-F s ∧ F t-F s≤K*(t-s)
    let J := fun F : ℝ → ℝ => ∫ t in (0:ℝ)..1,F t
    let h := fun m : ℝ => m^2/(2*K)
    (∃ F G,shape z F ∧ shape (1-z) G ∧ J F=A ∧ z+J G=B) ↔
      A∈Icc (h z) (z-h z) ∧ B-z∈Icc (h (1-z)) (1-z-h (1-z)) := by
  intro shape J h
  have cell m y (mp : 0<m) (mk : m<K) : (∃ F,shape m F ∧ J F=y) ↔ y∈Icc (h m) (m-h m) := by
    let U := fun t : ℝ => min m (K*t); let L := fun t : ℝ => m-U (1-t); let r := m/K
    have rp : 0<r := div_pos mp kp; have ru : r<1 := (div_lt_one kp).mpr mk
    have kr : K*r=m := by dsimp only [r]; field_simp
    have uok : shape m U := by
      refine ⟨by dsimp only [U]; fun_prop,by simp [U,mp.le],by simp [U,mk.le],?_⟩
      intro s t st; have kst := mul_le_mul_of_nonneg_left st kp.le; dsimp only [U]
      exact ⟨sub_nonneg.mpr (min_le_min_left m kst),by
        rcases le_total m (K*s) with l|l
        · rw [min_eq_left l,min_eq_left (l.trans kst)]; nlinarith only [kst]
        · rw [min_eq_right l]; linarith only [min_le_right m (K*t)]⟩
    have lok : shape m L := by
      refine ⟨by dsimp [L,U]; fun_prop,by simp [L,uok.2.2.1],by simp [L,uok.2.1],?_⟩
      intro s t st; have v := uok.2.2.2 (1-t) (1-s) (by linarith only [st])
      dsimp only [L]; constructor <;> linarith only [v.1,v.2]
    have uj : J U=m-h m := by
      dsimp only [J]; rw [←integral_add_adjacent_intervals (uok.1.intervalIntegrable 0 r)
        (uok.1.intervalIntegrable r 1)]
      have one : (∫ t in (0:ℝ)..r,U t)=∫ t in (0:ℝ)..r,K*t := by
        apply integral_congr; rw [uIcc_of_le rp.le]; intro x hx; exact min_eq_right
          (kr ▸ mul_le_mul_of_nonneg_left hx.2 kp.le)
      have two : (∫ t in r..1,U t)=∫ _ in r..(1:ℝ),m := by
        apply integral_congr; rw [uIcc_of_le ru.le]; intro x hx; exact min_eq_left
          (kr ▸ mul_le_mul_of_nonneg_left hx.1 kp.le)
      rw [one,two,intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
      dsimp only [h,r]; simp only [smul_eq_mul]; field_simp; ring
    have lj : J L=h m := by
      change (∫ t in (0:ℝ)..1,m-U (1-t))=_
      rw [integral_sub (continuous_const.intervalIntegrable _ _) ((by dsimp [U]; fun_prop :
        Continuous (fun t : ℝ => U (1-t))).intervalIntegrable _ _),
        intervalIntegral.integral_const,integral_comp_sub_left]
      simp only [sub_self,sub_zero,one_smul]; change m-J U=_; rw [uj]; ring
    constructor
    · rintro ⟨F,ok,rfl⟩
      have between t (ti : t∈Icc (0:ℝ) 1) : L t≤F t ∧ F t≤U t := by
        have first := ok.2.2.2 0 t ti.1; have last := ok.2.2.2 t 1 ti.2
        rw [ok.2.1,sub_zero,sub_zero] at first; rw [ok.2.2.1] at last
        constructor
        · dsimp only [L,U]; rcases le_total m (K*(1-t)) with q|q
          · rw [min_eq_left q]; linarith only [first.1]
          · rw [min_eq_right q]; linarith only [last.2]
        · exact le_min (by linarith only [last.1]) first.2
      exact ⟨lj ▸ integral_mono_on zero_le_one (lok.1.intervalIntegrable _ _)
        (ok.1.intervalIntegrable _ _) (fun t ti => (between t ti).1),
        uj ▸ integral_mono_on zero_le_one (ok.1.intervalIntegrable _ _)
        (uok.1.intervalIntegrable _ _) (fun t ti => (between t ti).2)⟩
    · intro yb; let den := m-h m-h m
      have dn : 0<den := by
        dsimp only [den,h]; field_simp; nlinarith only [mul_pos mp (sub_pos.mpr mk)]
      let v := (y-h m)/den; have vn : 0≤v := div_nonneg (sub_nonneg.mpr yb.1) dn.le
      have vu : v≤1 := (div_le_one dn).mpr (by dsimp only [den]; linarith only [yb.2])
      have hit : v*den=y-h m := div_mul_cancel₀ _ dn.ne'
      let F := fun s => (1-v)*L s+v*U s
      refine ⟨F,⟨lok.1.const_mul _ |>.add (uok.1.const_mul _),by simp [F,lok.2.1,uok.2.1],
        by dsimp only [F]; rw [lok.2.2.1,uok.2.2.1]; ring,?_⟩,?_⟩
      · intro s t st; have f := lok.2.2.2 s t st; have g := uok.2.2.2 s t st; dsimp only [F]
        constructor
        · nlinarith only [mul_nonneg (sub_nonneg.mpr vu) f.1,mul_nonneg vn g.1]
        · nlinarith only [mul_le_mul_of_nonneg_left f.2 (sub_nonneg.mpr vu),
            mul_le_mul_of_nonneg_left g.2 vn]
      · dsimp only [J,F]; rw [integral_add ((lok.1.const_mul _).intervalIntegrable _ _)
          ((uok.1.const_mul _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
        change (1-v)*J L+v*J U=y; rw [lj,uj]; dsimp only [den] at hit; linarith only [hit]
  have u := cell z A zi.1 ((le_max_left _ _).trans_lt cap)
  have v := cell (1-z) (B-z) (sub_pos.mpr zi.2) ((le_max_right _ _).trans_lt cap)
  constructor
  · rintro ⟨F,G,ff,gg,a,b⟩; exact ⟨u.mp ⟨_,ff,a⟩,v.mp ⟨_,gg,by linarith only [b]⟩⟩
  · rintro ⟨x,y⟩; obtain ⟨F,ff,a⟩ := u.mpr x; obtain ⟨G,gg,b⟩ := v.mpr y
    exact ⟨F,G,ff,gg,a,by linarith only [b]⟩

end InformationTheory
