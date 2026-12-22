/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

namespace InformationTheory
open Set MeasureTheory

/-- **Two symmetric one-bit cuts for triangular location and scale noise.**
The difference of two independent unit-uniform errors has a triangular density. Around
location zero and scale one, use upper-tail bits from cutoffs $t$ and $-t$, $0<t<1$.
Mix the two cutoff settings in proportions $w,1-w$. At fixed $t$ balanced allocation is
the unique maximizer of the location-scale information determinant. Unlike a design
with an interior optimal cutoff, the balanced determinant increases right up to the edge:
its supremum is $4$, not attained by any regular interior pair.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent uniform observations).
Proved here: the interior tail integral and its derivatives, the best allocation between the cuts,
and the sharp but unattained upper bound for the stated determinant.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem triangular_cut_information_boundary :
    let q := fun t : ℝ => (1-t)^2/2
    let J := fun t : ℝ => (1-t)^2/(q t*(1-q t))
    let det := fun t w : ℝ => J t*(t^2*J t)-((2*w-1)*t*J t)^2
    (∀ t∈Ioo (0:ℝ) 1,(∫ v in (0:ℝ)..(1-t),1-t-v)=q t ∧
      HasDerivAt (fun u : ℝ => q (t-u)) (1-t) 0 ∧
      HasDerivAt (fun s : ℝ => q (t/s)) (t*(1-t)) 1 ∧
      J t=4/(1+2*t-t^2) ∧ ∀ w : ℝ,
        det t w≤det t (1/2) ∧ (det t w=det t (1/2) ↔ w=1/2)) ∧
      StrictMonoOn (fun t => det t (1/2)) (Ioo 0 1) ∧
      (∀ t∈Ioo (0:ℝ) 1,∀ w : ℝ,det t w<4) ∧
      IsLUB {z : ℝ | ∃ t∈Ioo (0:ℝ) 1,∃ w∈Icc (0:ℝ) 1,z=det t w} 4 := by
  intro q J det
  let den := fun t : ℝ => 1+2*t-t^2
  have dp t (p : t∈Ioo (0:ℝ) 1) : 1≤den t := by
    dsimp only [den]; nlinarith only [p.1,mul_nonneg p.1.le (sub_nonneg.mpr p.2.le)]
  have pos t (p : t∈Ioo (0:ℝ) 1) := lt_of_lt_of_le zero_lt_one (dp t p)
  have info t (p : t∈Ioo (0:ℝ) 1) : J t=4/den t := by
    have z : 1-q t=den t/2 := by dsimp [q,den]; ring
    dsimp only [J]; rw [z]; dsimp only [q]; field_simp [(sub_pos.mpr p.2).ne',(pos t p).ne']; ring
  have bal t : det t (1/2)=(t*J t)^2 := by dsimp only [det]; ring
  have opt t (p : t∈Ioo (0:ℝ) 1) w : det t w≤det t (1/2) ∧ (det t w=det t (1/2) ↔ w=1/2) := by
    have rank : 0<t*J t := by rw [info t p]; exact mul_pos p.1 (div_pos (by norm_num) (pos t p))
    have e : det t (1/2)-det t w=((2*w-1)*(t*J t))^2 := by dsimp only [det]; ring
    refine ⟨sub_nonneg.mp (e ▸ sq_nonneg _),⟨?_,?_⟩⟩
    · intro eq; rw [eq,sub_self] at e
      have z := (mul_eq_zero.mp (sq_eq_zero_iff.mp e.symm)).resolve_right rank.ne'
      linarith only [z]
    · rintro rfl; rfl
  have gap t (p : t∈Ioo (0:ℝ) 1) : 2-t*J t=2*((1-t)*(1+t))/den t := by
    rw [info t p]; field_simp [(pos t p).ne']; dsimp only [den]; ring
  have bounds t (p : t∈Ioo (0:ℝ) 1) : 0<t*J t ∧ t*J t<2 := by
    refine ⟨by rw [info t p]; exact mul_pos p.1 (div_pos (by norm_num) (pos t p)),?_⟩
    apply sub_pos.mp; rw [gap t p]
    exact div_pos (by have := p.1; have := sub_pos.mpr p.2; positivity) (pos t p)
  have cap t (p : t∈Ioo (0:ℝ) 1) w : det t w<4 := by
    apply (opt t p w).1.trans_lt; rw [bal]
    exact_mod_cast (sq_lt_sq₀ (bounds t p).1.le (by norm_num)).mpr (bounds t p).2
  refine ⟨?_,?_,cap,⟨?_,?_⟩⟩
  · intro t p; refine ⟨?_,?_,?_,info _ p,opt _ p⟩
    · rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((show Continuous (fun v : ℝ => v) from continuous_id).intervalIntegrable _ _),integral_id,
        intervalIntegral.integral_const]; simp [q]; ring
    · convert ((((hasDerivAt_id (0:ℝ)).const_sub t).const_sub 1).pow 2).div_const 2 using 1 <;>
        simp [q]
    · have deriv := (hasDerivAt_const (1:ℝ) t).div (hasDerivAt_id 1) (by norm_num)
      convert ((deriv.const_sub 1).pow 2).div_const 2 using 1 <;> simp [q]; ring
  · intro a pa b pb lt; change det a (1/2)<det b (1/2); rw [bal,bal]
    apply (sq_lt_sq₀ (bounds a pa).1.le (bounds b pb).1.le).mpr
    rw [info _ pa,info _ pb,←mul_div_assoc,←mul_div_assoc,div_lt_div_iff₀ (pos _ pa) (pos _ pb)]
    have e : 0<1+a*b := by have := pa.1; have := pb.1; positivity
    dsimp only [den]; nlinarith only [mul_pos (sub_pos.mpr lt) e]
  · rintro _ ⟨t,p,w,_,rfl⟩; exact (cap t p w).le
  · intro u ub; by_contra! bad; let δ := min (1/2) ((4-u)/32); let t := 1-δ
    have ep : 0<δ := lt_min (by norm_num) (by linarith only [bad])
    have ehi : δ≤1/2 := min_le_left _ _; have elo : δ≤(4-u)/32 := min_le_right _ _
    have pt : t∈Ioo (0:ℝ) 1 := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
    have z := gap t pt; have q0 := bounds t pt
    have loss : 2-t*J t≤4*δ := by
      rw [z]; apply (div_le_iff₀ (pos t pt)).mpr
      have e := mul_le_mul_of_nonneg_left (dp t pt) (show 0≤4*δ by positivity)
      change 2*((1-(1-δ))*(1+(1-δ)))≤4*δ*den t; nlinarith only [e,sq_nonneg δ]
    have lim := ub (show det t (1/2)∈_ from ⟨t,pt,1/2,by constructor <;> norm_num,rfl⟩)
    rw [bal] at lim
    have e := mul_le_mul_of_nonneg_left loss (show 0≤2+t*J t by linarith only [q0.1])
    nlinarith only [e,lim,elo,mul_nonneg ep.le (sub_nonneg.mpr q0.2.le),bad]

end InformationTheory
