/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith

/-!
# Cardinality bounds for spherical codes

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.4, Lemma 4.4.3(1)–(2), pp. 83–86.
-/

public section

namespace SphericalCode

open Finset Module
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- **Dimension bound for nonpositive inner products.** Let $v_i$ be a finite indexed family
in a finite-dimensional real inner-product space $E$. If every vector is nonzero and
$\langle v_i,v_j\rangle\le 0$ whenever $i\ne j$, then $|\iota|\le 2\dim E$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.4, Lemma 4.4.3(1), pp. 83–86. -/
theorem card_le_two_mul_finrank [FiniteDimensional ℝ E] (v : ι → E)
    (hv : ∀ i, v i ≠ 0) (hip : Pairwise fun i j ↦ inner ℝ (v i) (v j) ≤ 0) :
    Fintype.card ι ≤ 2 * finrank ℝ E := by
  classical
  obtain ⟨f,hf⟩ := exists_dual_forall_apply_ne_zero (K := ℝ) v hv
  have half (g : Dual ℝ E) (s : Finset ι) (hs : ∀ i ∈ s, 0 < g (v i)) :
      s.card ≤ finrank ℝ E := by
    have hlin := LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero (innerₗ E)
      (fun x hx ↦ real_inner_self_pos.mpr hx) g (fun i : s ↦ v i.val)
      (fun i ↦ hs i.val i.property) (fun _ _ h ↦ hip (Subtype.val_injective.ne h))
    simpa using hlin.fintype_card_le_finrank
  let p (i : ι) := 0 < f (v i)
  have hp := half f (univ.filter p) fun i hi ↦ (mem_filter.mp hi).2
  have hn := half (-f) (univ.filter fun i ↦ ¬p i) fun i hi ↦ by
    have h : ¬0 < f (v i) := (mem_filter.mp hi).2
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (hf i))
  have hsplit := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ] at hsplit
  omega

/-- **Bound from a uniform negative margin.** Let $\varepsilon>0$ and let $v_i$ be a finite
family of unit vectors in a real inner-product space. If $\langle v_i,v_j\rangle\le-\varepsilon$
for distinct indices, the number of indices is at most $1+1/\varepsilon$. No dimension
hypothesis on the ambient space is needed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.4, Lemma 4.4.3(2), pp. 83–85, gives the bound $1+1/\varepsilon$
for unit vectors in $\mathbb R^N$. Here the same bound is proved for a finite family in any
real inner-product space, without assuming that the ambient dimension is finite. -/
theorem card_le_one_add_inv (v : ι → E) {ε : ℝ} (hε : 0 < ε) (hu : ∀ i, ‖v i‖ = 1)
    (hip : Pairwise fun i j ↦ inner ℝ (v i) (v j) ≤ -ε) : (Fintype.card ι : ℝ) ≤ 1 + 1/ε := by
  classical
  have hdiag (i j : ι) : inner ℝ (v i) (v j) ≤ (if i = j then 1+ε else 0) - ε := by
    by_cases h : i = j
    · subst j; simp [hu]
    · simpa [h] using hip h
  have hn : 0 ≤ ∑ i, ∑ j, inner ℝ (v i) (v j) := by
    rw [sum_comm]
    simpa only [sum_inner, inner_sum] using real_inner_self_nonneg (x := ∑ i, v i)
  have h := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ hdiag i j))
  simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul] at h
  by_cases hz : Fintype.card ι = 0
  · rw [hz, Nat.cast_zero]; positivity
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hr : 0 ≤ 1 + ε - Fintype.card ι * ε := by
    apply (nonneg_of_mul_nonneg_right · hm)
    linarith only [hn, h]
  apply (le_of_mul_le_mul_right · hε)
  rw [add_mul, one_div_mul_cancel hε.ne', one_mul]
  linarith

end SphericalCode
