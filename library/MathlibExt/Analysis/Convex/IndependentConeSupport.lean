/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import MathlibExt.Analysis.Convex.LinearProgrammingBasic

/-!
# Positive coordinates on independent column supports

A nonnegative solution of $Ax=v$ can be reduced using only column indices already carrying
positive weight. The reduced coefficients are unique once the indices are specified; two
copies of a nonzero column can give different choices of support.
-/

public section

namespace MathlibExt.Analysis.Convex.LPBasic

open Finset Matrix

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

-- Proved here: extend a dependence among the selected columns by zero to obtain a kernel
-- direction supported on the basic point.
private theorem indep_on_basic_support (a : ι → E) (z : ι → ℝ)
    (hz : IsBasicPt (Fintype.linearCombination ℝ a) z) :
    LinearIndepOn ℝ a (↑(univ.filter fun i => z i ≠ 0) : Set ι) := by
  classical
  let s := univ.filter fun i => z i ≠ 0
  apply linearIndepOn_finset_iff.mpr
  intro d hd i hi
  let w (j : ι) : ℝ := if j ∈ s then d j else 0
  have hw : Fintype.linearCombination ℝ a w = 0 := by
    simpa [Fintype.linearCombination_apply, w, sum_filter, ite_smul, s] using hd
  have hw0 := hz w hw (fun j hj => by simp [w, s, hj])
  exact (show w i = d i from ite_eq_left hi).symm.trans (congrFun hw0 i)

/-- **Support reduction for conic coordinates.** Suppose $v=\sum_i x_i a_i$ with $x_i\ge 0$.
One can retain indices $J$ only from the positive entries of $x$, so the retained vectors are
independent and admit positive coefficients for $v$. On that $J$, even allowing arbitrary
real coefficients yields no second solution. The selected support is empty exactly for $v=0$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §7.6, Lemma 7.6, pp. 191–192, (7.22)–(7.24); proved here
for indexed vectors in a real module. -/
theorem exists_independent_positive_support (a : ι → E) {x : ι → ℝ} {v : E}
    (hx : 0 ≤ x) (hv : ∑ i, x i • a i = v) :
    ∃ J : Finset ι, (∀ i ∈ J, 0 < x i) ∧ LinearIndependent ℝ (fun i : J => a i) ∧
      (J = ∅ ↔ v = 0) ∧ ∃ u : J → ℝ, (∀ i, 0 < u i) ∧ (∑ i, u i • a i = v) ∧
        ∀ w : J → ℝ, (∑ i, w i • a i = v) → w = u := by
  classical
  let S := univ.filter fun i => x i = 0
  let cost : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ S, LinearMap.proj i
  have cost_apply (w : ι → ℝ) : cost w = ∑ i ∈ S, w i := by simp [cost, LinearMap.sum_apply]
  have cost_zero : cost x = 0 := by
    rw [cost_apply]
    exact sum_eq_zero fun i hi => (mem_filter.mp hi).2
  obtain ⟨z, hz, hcomb, hcost, hb⟩ := exists_basic_optimal (Fintype.linearCombination ℝ a) cost v
    hx (by simpa only [Fintype.linearCombination_apply] using hv)
    (fun w hw _ => by rw [cost_zero, cost_apply]; exact sum_nonneg fun i _ => hw i)
  let J := univ.filter fun i => z i ≠ 0
  have hzpos (i : J) : 0 < z i := (hz i).lt_of_ne (mem_filter.mp i.property).2.symm
  have hli : LinearIndependent ℝ (fun i : J => a i) := indep_on_basic_support a z hb
  have hsum : ∑ i : J, z i • a i = v := by
    rw [sum_coe_sort J (fun i => z i • a i)]
    calc
      _ = ∑ i, z i • a i := sum_subset (subset_univ _) fun i _ hi => by
        have hzi : z i = 0 := by simpa [J] using hi
        rw [hzi, zero_smul]
      _ = v := hcomb
  have uniq (w : J → ℝ) (hw : ∑ i, w i • a i = v) : w = fun i : J => z i :=
    funext (Fintype.linearIndependent_iffₛ.mp hli w _ (hw.trans hsum.symm))
  refine ⟨J, fun i hi => ?_, hli, ⟨?_, ?_⟩, _, hzpos, hsum, uniq⟩
  · apply (hx i).lt_of_ne
    intro he
    have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ i, he.symm⟩
    rw [cost_zero, cost_apply] at hcost
    exact (mem_filter.mp hi).2 ((sum_eq_zero_iff_of_nonneg fun j _ => hz j).mp hcost i hiS)
  · intro hJ
    have : IsEmpty ↥J := ⟨fun i => Finset.notMem_empty i.val (hJ ▸ i.property)⟩
    simpa using hsum.symm
  · intro hv0
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hw := congrFun (uniq 0 (by simp [hv0])) ⟨i, hi⟩
    exact (hzpos ⟨i, hi⟩).ne hw

/-- **Independent columns for a feasible right-hand side.** From a nonnegative solution of
$Ax=v$, choose original column indices $J$ with positive input weights. The columns indexed
by $J$ are independent, their positive coordinates give $v$, and those coordinates are unique
on $J$. For $v=0$ the representation has no columns.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §7.6, Lemma 7.6, pp. 191–192, (7.22)–(7.24). -/
theorem exists_independent_positive_column_support {m : Type*} (A : Matrix m ι ℝ)
    {x : ι → ℝ} {v : m → ℝ} (hx : 0 ≤ x) (hAx : A *ᵥ x = v) :
    ∃ J : Finset ι, (∀ i ∈ J, 0 < x i) ∧ LinearIndependent ℝ (fun i : J => A.col i) ∧
      (J = ∅ ↔ v = 0) ∧ ∃ u : J → ℝ, (∀ i, 0 < u i) ∧ (∑ i, u i • A.col i = v) ∧
        ∀ w : J → ℝ, (∑ i, w i • A.col i = v) → w = u := by
  apply exists_independent_positive_support A.col hx
  rw [← hAx]
  funext j
  simp [mulVec, dotProduct, mul_comm]

end MathlibExt.Analysis.Convex.LPBasic
