/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Exchangeable increment covariance gives a sharp cost for irregular interpolation gaps.**
Fix $v>0$. Suppose increments have diagonal variance $v+c$ and off-diagonal covariance $c$. Inside
a gap of $m$ steps, predicting the centered partial sum from the centered observed total,
minimizing mean squared error, has unique linear coefficient $j/m$ whenever the total has positive variance. The sum of the minimized
errors over all unobserved positions is $v(m^2-1)/6$: the common covariance cancels. For
positive integer gaps of a fixed sum and count, each unit above or below the two balanced
sizes incurs an exact nonnegative quadratic penalty. Equality permits only the two consecutive
balanced sizes.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear prediction from correlated measurements).
Proved here: gapwise linear risks and the sharp discrete observation-calendar penalty.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exchangeable_gap_interpolation_cost (v : ℝ) (vp : 0 < v) :
    let risk := fun (m j a c : ℝ) => j*v+j^2*c-2*a*(j*v+j*m*c)+a^2*(m*v+m^2*c)
    let cost := fun m : ℕ => ∑ j∈range m,risk m j ((j:ℝ)/m) 0
    (∀ m j : ℕ,j≤m → ∀ a c : ℝ,
      let K := fun n k : ℕ => ∑ i∈range n,∑ h∈range k,((if i=h then v else 0)+c)
      K j j-2*a*K j m+a^2*K m m=risk m j a c) ∧
    (∀ m j : ℕ,0<m → ∀ c : ℝ,0<(m:ℝ)*v+m^2*c → ∀ a : ℝ,
      risk m j a c=v*j*(m-j)/m+((m:ℝ)*v+m^2*c)*(a-j/m)^2 ∧
      (risk m j a c=v*j*(m-j)/m ↔ a=j/m)) ∧
      (∀ m : ℕ,0<m → cost m=v*((m:ℝ)^2-1)/6) ∧
      ∀ {ι : Type} [Fintype ι] (m : ι → ℕ) (q s : ℕ), (∀ i,0<m i) →
        (∑ i,m i)=Fintype.card ι*q+s →
        let n : ℝ := Fintype.card ι
        let base := v/6*(n*((q:ℝ)^2-1)+s*(2*(q:ℝ)+1))
        (∑ i,cost (m i))-base=v/6*(∑ i,((m i:ℝ)-q)*((m i:ℝ)-q-1)) ∧
        base≤∑ i,cost (m i) ∧ (base=∑ i,cost (m i) ↔ ∀ i,m i=q ∨ m i=q+1) := by
  intro risk cost
  have form (m j : ℕ) (mp : 0<m) a c : risk m j a c=v*j*((m:ℝ)-j)/m+
      ((m:ℝ)*v+m^2*c)*(a-j/m)^2 := by
    dsimp only [risk]; have nz : (m:ℝ)≠0 := by exact_mod_cast mp.ne'
    field_simp [nz]; ring
  have first (m : ℕ) : (∑ j∈range m,(j:ℝ))=(m:ℝ)*(m-1)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; push_cast; ring
  have second (m : ℕ) : (∑ j∈range m,(j:ℝ)^2)=(m:ℝ)*(m-1)*(2*m-1)/6 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; push_cast; ring
  have total (m : ℕ) (mp : 0<m) : cost m=v*((m:ℝ)^2-1)/6 := by
    dsimp only [cost]; have row (j : ℕ) : risk m j ((j:ℝ)/m) 0=(v/m)*((m:ℝ)*j-j^2) := by
      rw [form m j mp]; ring
    simp_rw [row]; rw [←mul_sum,sum_sub_distrib,←mul_sum,first,second]; field_simp; ring
  refine ⟨?_,?_,total,?_⟩
  · intro m j inside a c K
    have block n k (le : n≤k) : K n k=n*v+n*k*c := by
      dsimp only [K]; apply Eq.trans (sum_congr rfl (g:=fun _ => v+k*c) ?_)
      · rw [sum_const,card_range,nsmul_eq_mul]; ring
      · intro i hi; rw [sum_add_distrib]; have ik := mem_range.mpr ((mem_range.mp hi).trans_le le)
        simp [ik]
    rw [block j j le_rfl,block j m inside,block m m le_rfl]; dsimp only [risk]; ring
  · intro m j mp c pos a; refine ⟨form m j mp a c,?_⟩
    rw [form m j mp]; simp [pos.ne',sub_eq_zero]
  · intro ι _ m q s mp totalM n base
    have mass : (∑ i,(m i:ℝ))=n*q+s := by dsimp only [n]; exact_mod_cast totalM
    let term := fun i => ((m i:ℝ)-q)*((m i:ℝ)-q-1)
    have split : (∑ i,cost (m i))-base=v/6*(∑ i,term i) := by
      have row i : cost (m i)=v/6*(term i+(2*(q:ℝ)+1)*(m i)-((q:ℝ)^2+q+1)) := by
        rw [total _ (mp i)]; dsimp only [term]; ring
      simp_rw [row]; rw [←mul_sum,sum_sub_distrib,sum_add_distrib,←mul_sum,mass,sum_const,
        card_univ,nsmul_eq_mul]; dsimp only [base,n]; ring
    have nn i : 0≤term i := by
      by_cases l : m i≤q
      · have h : (m i:ℝ)≤q := by exact_mod_cast l
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [h]) (by linarith only [h])
      · have h : (q:ℝ)+1≤m i := by exact_mod_cast (show q+1≤m i by omega)
        exact mul_nonneg (by linarith only [h]) (by linarith only [h])
    have coeff : 0<v/6 := by positivity
    refine ⟨split,
      sub_nonneg.mp (split ▸ mul_nonneg coeff.le (sum_nonneg (fun i _ => nn i))),⟨?_,?_⟩⟩
    · intro eq i; rw [eq,sub_self] at split
      have tot := (mul_eq_zero.mp split.symm).resolve_left coeff.ne'
      have z := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp tot i (mem_univ _)
      rcases mul_eq_zero.mp z with h|h
      · exact Or.inl (by exact_mod_cast sub_eq_zero.mp h)
      · exact Or.inr (by exact_mod_cast (show (m i:ℝ)=(q:ℝ)+1 by linarith only [h]))
    · intro all; have z : (∑ i,term i)=0 := by
        apply sum_eq_zero; intro i _; dsimp only [term]
        rcases all i with h|h <;> rw [h] <;> push_cast <;> ring
      rw [z,mul_zero] at split; exact (sub_eq_zero.mp split).symm

end InformationTheory
