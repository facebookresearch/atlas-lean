/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset Set

/-- **Reverse water-filling minimizes the parallel Gaussian source rate functional.**
Let $v_i>0$ be finitely many component variances and let $0<D\le\sum_i v_i$ be a total
distortion budget. A positive level $t$ exists with $\sum_i\min(v_i,t)=D$. Among positive
distortion allocations of total at most $D$, clipping each variance at $t$ minimizes the
sum of scalar rates $\frac12\sum_i\max(0,\log(v_i/d_i))$ in nats. The minimizing allocation
is unique; allocating more than the variance to any component cannot improve it.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.21(b), displayed parallel Gaussian reverse-water
allocation, p. 550. The exercise asks for Gaussian rate–distortion in terms of clipped
eigenvalues. The separate finite optimization in nats over positive distortion allocations,
existence of a level and uniqueness of the allocation are proved here, not the operational
coding theorem. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reverse_water_allocation {I : Type*} [Fintype I] (v : I → ℝ) (vp : ∀ i, 0 < v i)
    (D : ℝ) (d0 : 0 < D) (ds : D ≤ ∑ i, v i) :
    let cost := fun d : I → ℝ => (∑ i, max 0 (log (v i / d i))) / 2
    ∃ t : ℝ, 0 < t ∧ (∑ i, min (v i) t) = D ∧
      ∀ d : I → ℝ, (∀ i, 0 < d i) → (∑ i, d i) ≤ D →
        cost (fun i => min (v i) t) ≤ cost d ∧
        (cost d = cost (fun i => min (v i) t) ↔ ∀ i, d i = min (v i) t) := by
  classical
  let f := fun t : ℝ => ∑ i, min (v i) t
  let V := ∑ i,v i
  have v0 : 0≤V := sum_nonneg fun i _ => (vp i).le
  have lo : f 0=0 := by simp [f,min_eq_right (vp _).le]
  have hi : f V=V := by
    dsimp only [f]
    apply sum_congr rfl
    intro i _
    exact min_eq_left (single_le_sum (fun j _ => (vp j).le) (mem_univ i))
  have fc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨t,ht,st⟩ := intermediate_value_Icc v0 fc.continuousOn
    (show D ∈ Set.Icc (f 0) (f V) by rw [lo,hi]; exact ⟨d0.le,ds⟩)
  have tp : 0<t := lt_of_le_of_ne ht.1 (fun h => by rw [← h,lo] at st; linarith)
  let c := fun i => min (v i) t
  have cp i : 0<c i := lt_min (vp i) tp
  intro cost; refine ⟨t,tp,st,?_⟩; intro d dp sumd
  let z := fun i => min (v i) (d i)
  have zp i : 0<z i := lt_min (vp i) (dp i)
  have rate (x a : ℝ) (xp : 0<x) (ap : 0<a) : max 0 (log (a/x))=log a-log (min a x) := by
    rcases le_total a x with h|h
    · rw [min_eq_left h,sub_self,
        max_eq_left (log_nonpos (div_nonneg ap.le xp.le) ((div_le_one xp).mpr h))]
    · rw [min_eq_right h,max_eq_right (log_nonneg ((one_le_div xp).mpr h)),log_div ap.ne' xp.ne']
  have non i : t*(log (c i)-log (z i))+(z i-c i) ≥ 0 := by
    have h := log_le_sub_one_of_pos (div_pos (zp i) (cp i)); rw [log_div (zp i).ne' (cp i).ne'] at h
    have a := mul_le_mul_of_nonneg_right h (cp i).le
    simp only [sub_mul,div_mul_cancel₀ _ (cp i).ne',one_mul] at a
    rcases le_total (v i) t with e|e
    · have l : log (z i)≤log (c i)  := log_le_log (zp i)
        (by dsimp [z,c]; rw [min_eq_left e]; exact min_le_left _ _)
      nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right (v i) t)) (sub_nonneg.mpr l)]
    · dsimp only [c] at *; rw [min_eq_right e] at *; linarith
  have strict i (ne : z i≠c i) : 0<t*(log (c i)-log (z i))+(z i-c i) := by
    have h := log_lt_sub_one_of_pos (div_pos (zp i) (cp i))
      (fun h => ne ((div_eq_one_iff_eq (cp i).ne').mp h)); rw [log_div (zp i).ne' (cp i).ne'] at h
    have a := mul_lt_mul_of_pos_right h (cp i)
    simp only [sub_mul,div_mul_cancel₀ _ (cp i).ne',one_mul] at a
    rcases le_total (v i) t with e|e
    · have l : log (z i)≤log (c i)  := log_le_log (zp i)
        (by dsimp [z,c]; rw [min_eq_left e]; exact min_le_left _ _)
      nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right (v i) t)) (sub_nonneg.mpr l)]
    · dsimp only [c] at *; rw [min_eq_right e] at *; linarith
  have cd : ∑ i,c i=D := st
  have zd : (∑ i,z i)≤D := (sum_le_sum fun i _ => min_le_right (v i) (d i)).trans sumd
  have form : cost d-cost c = (∑ i,(log (c i)-log (z i)))/2 := by
    dsimp only [cost]; simp_rw [rate _ _ (dp _) (vp _),rate _ _ (cp _) (vp _),
      show ∀ i,min (v i) (c i)=c i by intro i; exact min_eq_right (min_le_left _ _),
      sum_sub_distrib]; dsimp only [z]; ring
  let slack := fun i => t*(log (c i)-log (z i))+(z i-c i)
  have iden : (∑ i,slack i) = t*(2*(cost d-cost c))+(∑ i,z i)-D := by
    rw [form]; dsimp [slack]; rw [sum_add_distrib,← mul_sum,sum_sub_distrib (f := z),cd]; ring
  have nn := sum_nonneg (s := univ) fun i _ => non i
  change 0≤∑ i,slack i at nn; rw [iden] at nn
  have bd : cost c≤cost d := by by_contra! hh; nlinarith [mul_pos tp (sub_pos.mpr hh)]
  refine ⟨bd,?_⟩; constructor
  · intro eq; change cost d=cost c at eq
    have zz : (∑ i,slack i)=0 := by rw [eq] at nn; rw [iden,eq]; linarith
    have zc (i : I) : z i=c i := by
      by_contra ne
      have h := single_le_sum (s := univ) (f := slack) (fun j _ => non j) (mem_univ i)
      rw [zz] at h
      exact (not_lt_of_ge h) (strict i ne)
    have zz' : (∑ i,z i)=D := by simp_rw [zc,cd]
    have le : (∑ i,z i) ≤ ∑ i,d i := sum_le_sum fun i _ => min_le_right _ _
    have total : (∑ i,(d i-z i))=0 := by rw [sum_sub_distrib]; linarith
    intro i; have h := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.mpr (min_le_right (v i) (d i)))).mp total i (mem_univ i)
    change d i-z i=0 at h
    linarith [zc i]
  · intro eq; rw [funext eq]

end InformationTheory
