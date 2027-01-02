/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

/-- **How to divide a fixed sample budget between two crossed panels.** Evaluate every pair
consisting of one observation from each independent panel. Suppose the covariance of two pair
scores is the sum of a common-row contribution $a$, a common-column contribution $b$, and a
same-cell interaction contribution $d$. Assume positive integer panel sizes, $a,b>0$ and $d\ge0$.
With panel sizes $m,n$ the variance of their grand mean is $a/m+b/n+d/(mn)$. Over positive real
splits of a fixed total size $T>0$, the optimal split is in the ratio $\sqrt{a+d/T}:\sqrt{b+d/T}$.
The exact excess variance, not just its minimum, is determined by the deviation from this ratio.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (variance in a linear observation model).
Proved here: the crossed-panel variance and its interaction-adjusted sample split.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem cross_panel_risk_allocation (a b d T : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (ht : 0 < T) :
    let R := fun x y : ℝ => a/x+b/y+d/(x*y)
    let A := sqrt (a+d/T); let B := sqrt (b+d/T)
    let x₀ := T*A/(A+B)
    (∀ m n : ℕ,let M := m+1; let N := n+1
      let K := fun (i k : Fin M) (j l : Fin N) => (if i=k then a else 0)+
        (if j=l then b else 0)+(if i=k ∧ j=l then d else 0)
      (∑ i,∑ j,∑ k,∑ l,K i k j l)/(((M:ℝ)*N)^2)=R M N) ∧ x₀∈Set.Ioo 0 T ∧
      IsLeast {z | ∃ x∈Set.Ioo 0 T,R x (T-x)=z} ((A+B)^2/T) ∧ ∀ x∈Set.Ioo 0 T,
        R x (T-x)-(A+B)^2/T=((T-x)*A-x*B)^2/(T*x*(T-x)) ∧
          (R x (T-x)=(A+B)^2/T ↔ x=x₀) := by
  classical
  intro R A B x₀
  have ap : 0<a+d/T := add_pos_of_pos_of_nonneg ha (div_nonneg hd ht.le)
  have bp : 0<b+d/T := add_pos_of_pos_of_nonneg hb (div_nonneg hd ht.le)
  have Apos : 0<A := sqrt_pos.mpr ap; have Bpos : 0<B := sqrt_pos.mpr bp
  have pos := add_pos Apos Bpos
  have valid : x₀∈Set.Ioo 0 T := ⟨div_pos (mul_pos ht Apos) pos,
    (div_lt_iff₀ pos).mpr (by nlinarith only [mul_pos ht Bpos])⟩
  have id x (h : x∈Set.Ioo 0 T) : R x (T-x)-(A+B)^2/T=((T-x)*A-x*B)^2/(T*x*(T-x)) := by
    have u : A^2=a+d/T := sq_sqrt ap.le; have v : B^2=b+d/T := sq_sqrt bp.le
    have eq : R x (T-x)=A^2/x+B^2/(T-x) := by
      rw [u,v]; dsimp only [R]; field_simp [ht.ne',h.1.ne',(sub_pos.mpr h.2).ne']; ring
    rw [eq]; field_simp [ht.ne',h.1.ne',(sub_pos.mpr h.2).ne']; ring
  have ties x (h : x∈Set.Ioo 0 T) : R x (T-x)=(A+B)^2/T ↔ x=x₀ := by
    have den := mul_pos (mul_pos ht h.1) (sub_pos.mpr h.2)
    rw [←sub_eq_zero,id x h,div_eq_zero_iff,or_iff_left den.ne',sq_eq_zero_iff]
    dsimp only [x₀]; rw [eq_div_iff pos.ne']; constructor <;> intro e <;> linarith only [e]
  refine ⟨?_,valid,⟨⟨x₀,valid,(ties _ valid).mpr rfl⟩,?_⟩,fun x h => ⟨id x h,ties x h⟩⟩
  · intro m n M N K; dsimp only [K]; simp_rw [sum_add_distrib]
    simp [Finset.sum_ite_irrel,Finset.sum_ite_eq,
      ite_and, R, M, N]; field_simp
  · rintro _ ⟨x,h,rfl⟩; rw [←sub_nonneg,id x h]; exact div_nonneg (sq_nonneg _)
      (mul_pos (mul_pos ht h.1) (sub_pos.mpr h.2)).le

end InformationTheory
