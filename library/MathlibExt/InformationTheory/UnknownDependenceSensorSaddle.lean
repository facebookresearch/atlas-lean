/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **A strictly less discriminating sensor must be ignored under unknown within-class dependence.**
Two finite sensors have strictly positive class-weighted marginal masses $a_i,b_i$ and
$c_j,d_j$. The totals match within each class. No first-sensor cell ties the two classes,
and its overlap $S=\sum_i\min(a_i,b_i)$ is strictly below the second sensor's overlap.
Allow any joint law separately in each class with the specified margins. A randomized
decoder guarantees weighted error at most $S$ for every pair of such laws exactly when it
always chooses the cheaper error in the first sensor's cell, regardless of the second
reading. Uniqueness holds in every joint cell, not only after marginal averaging.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.7(b), p. 330, asks about weighted error in binary testing.
Proved here: pointwise rigidity of the robust decoder with dependence unspecified by class.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unknown_dependence_sensor_saddle {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] (a b : I → ℝ) (c d : J → ℝ)
    (ab : ∀ i, 0 < a i ∧ 0 < b i ∧ a i ≠ b i) (cd : ∀ j, 0 < c j ∧ 0 < d j)
    (ac : (∑ i, a i) = ∑ j, c j) (bd : (∑ i, b i) = ∑ j, d j)
    (sep : (∑ i, min (a i) (b i)) < ∑ j, min (c j) (d j)) (f : I → J → ℝ)
    (fi : ∀ i j, f i j ∈ Icc (0 : ℝ) 1) :
    let S := ∑ i,min (a i) (b i)
    let law := fun (U : I → J → ℝ) u v => (∀ i j,0≤U i j) ∧
      (∀ i,(∑ j,U i j)=u i) ∧ ∀ j,(∑ i,U i j)=v j
    let risk := fun (U V F : I → J → ℝ) => ∑ i,∑ j,(U i j*F i j+V i j*(1-F i j))
    (∀ U V,law U a c → law V b d → risk U V f≤S) ↔
      ∀ i j,f i j=if a i<b i then 1 else 0 := by
  classical
  intro S law risk; let r := fun i => min (a i) (b i)
  let t := fun j => min (c j) (d j); let T := ∑ j,t j; let k := fun j => t j/T
  have sp : 0<S := sum_pos (fun i _ => lt_min (ab i).1 (ab i).2.1) univ_nonempty
  have tp : 0<T := sp.trans sep
  have kp j : 0<k j := div_pos (lt_min (cd j).1 (cd j).2) tp
  have kn : (∑ j,k j)=1 := by
    dsimp only [k]; rw [←sum_div,show (∑ j,t j)=T from rfl,div_self tp.ne']
  have slack j : S*k j<t j := by
    dsimp only [k]; rw [←mul_div_assoc]; apply (div_lt_iff₀ tp).mpr
    nlinarith only [mul_pos (sub_pos.mpr sep) (lt_min (cd j).1 (cd j).2)]
  let Make := fun (u : I → ℝ) (v : J → ℝ) i j =>
    r i*k j+(u i-r i)*((v j-S*k j)/((∑ m,u m)-S))
  have build (u : I → ℝ) (v : J → ℝ) (sm : (∑ i,u i)=∑ j,v j) (ru : ∀ i,r i≤u i)
      (tv : ∀ j,t j≤v j) : law (Make u v) u v ∧ ∀ j,0<(v j-S*k j)/((∑ m,u m)-S) := by
    have vs : S<∑ j,v j := sep.trans_le (sum_le_sum fun j _ => tv j)
    have den := sub_pos.mpr (sm ▸ vs); let h := fun j => (v j-S*k j)/((∑ m,u m)-S)
    have hp j : 0<h j := div_pos (sub_pos.mpr ((slack j).trans_le (tv j))) den
    have hn : (∑ j,h j)=1 := by
      dsimp only [h]; rw [←sum_div,sum_sub_distrib,←mul_sum,kn,mul_one,←sm,div_self den.ne']
    refine ⟨⟨?_,?_,?_⟩,hp⟩
    · intro i j; exact add_nonneg (mul_nonneg (le_min (ab i).1.le (ab i).2.1.le) (kp j).le)
        (mul_nonneg (sub_nonneg.mpr (ru i)) (hp j).le)
    · intro i; change (∑ j,(r i*k j+(u i-r i)*h j))=u i
      rw [sum_add_distrib,←mul_sum,←mul_sum,kn,hn]; ring
    · intro j; change (∑ i,(r i*k j+(u i-r i)*h j))=v j
      rw [sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib]; change S*k j+((∑ i,u i)-S)*h j=v j
      dsimp only [h]; field_simp; ring
  let best := fun i (_ : J) => if a i<b i then (1:ℝ) else 0
  have exactRisk U V (hu : law U a c) (hv : law V b d) : risk U V best=S := by
    apply sum_congr rfl; intro i _; dsimp only [best]; split_ifs with l
    · simpa [min_eq_left l.le] using hu.2.1 i
    · simpa [min_eq_right (le_of_not_gt l)] using hv.2.1 i
  constructor
  · intro cert; obtain ⟨h₀,z₀⟩ := build a c ac (fun _ => min_le_left _ _) (fun _ => min_le_left _ _)
    obtain ⟨h₁,z₁⟩ := build b d bd (fun _ => min_le_right _ _) (fun _ => min_le_right _ _)
    let U := Make a c; let V := Make b d
    let gap := fun i j => U i j*f i j+V i j*(1-f i j)-(U i j*best i j+V i j*(1-best i j))
    have single i j : 0≤gap i j ∧ (gap i j=0 → f i j=best i j) := by
      rcases lt_or_gt_of_ne (ab i).2.2 with l|l
      · have diff : U i j<V i j := by
          dsimp only [U,V,Make,r]; rw [min_eq_left l.le]
          nlinarith only [mul_pos (sub_pos.mpr l) (z₁ j)]
        have be : best i j=1 := by simp [best,l]
        have val : gap i j=(V i j-U i j)*(1-f i j) := by dsimp only [gap]; rw [be]; ring
        rw [val,be]; refine ⟨mul_nonneg (sub_pos.mpr diff).le (sub_nonneg.mpr (fi i j).2),?_⟩
        intro e; linarith only [(mul_eq_zero.mp e).resolve_left (sub_pos.mpr diff).ne']
      · have diff : V i j<U i j := by
          dsimp only [U,V,Make,r]; rw [min_eq_right l.le]
          nlinarith only [mul_pos (sub_pos.mpr l) (z₀ j)]
        have be : best i j=0 := by simp [best,l.not_gt]
        have val : gap i j=(U i j-V i j)*f i j := by dsimp only [gap]; rw [be]; ring
        rw [val,be]; exact ⟨mul_nonneg (sub_pos.mpr diff).le (fi i j).1,fun e =>
          (mul_eq_zero.mp e).resolve_left (sub_pos.mpr diff).ne'⟩
    have cost : (∑ i,∑ j,gap i j)=risk U V f-risk U V best := by
      simp only [gap,risk,sum_sub_distrib]
    have bound := cert U V h₀ h₁; rw [exactRisk U V h₀ h₁] at cost; intro i j; apply (single i j).2
    have ij := single_le_sum (fun j _ => (single i j).1) (mem_univ j)
    have row := single_le_sum (f:=fun i => ∑ j : J,gap i j)
      (fun i _ => sum_nonneg fun j _ => (single i j).1) (mem_univ i)
    exact le_antisymm (by linarith only [ij,row,cost,bound]) (single i j).1
  · intro e U V hu hv; have eq : f=best := funext fun i => funext fun j => e i j
    rw [eq,exactRisk U V hu hv]

end InformationTheory
