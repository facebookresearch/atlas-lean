/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Nonconstant logarithmic weights on a fixed-product locus -/

namespace MetaMathlibExt
open Finset Real

/-- **Unequal logarithmic weights are unbounded on a fixed positive product.**
If two of the weights $w_i$ differ, positive factors $d_i$ can have any prescribed
product $A>0$ while $|\sum_i w_i\log d_i|$ exceeds any given $B>0$. All factors
outside the two specified coordinates may be taken equal to one.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
Lemma 8.1.10 and its proof, p. 90. -/
public theorem fixed_product_nonconstant_weighted_log_unbounded {n : ℕ} (w : Fin n → ℝ)
    (i j : Fin n) (h : w i ≠ w j) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ d : Fin n → ℝ, (∀ k, 0 < d k) ∧ (∏ k, d k) = A ∧
      B < |∑ k, w k * log (d k)| ∧ ∀ k, k ≠ i → k ≠ j → d k = 1 := by
  have ij : i ≠ j := fun e ↦ h (e ▸ rfl)
  let t := (B+1-w j*log A)/(w i-w j)
  let d (k : Fin n) := (if k=i then exp t else 1)*(if k=j then A/exp t else 1)
  refine ⟨d,?_,?_,?_,?_⟩
  · intro k; dsimp [d]; split <;> split <;> positivity
  · dsimp only [d]; rw [prod_mul_distrib]; simp only [prod_ite_eq',mem_univ,ite_true]
    rw [mul_comm,div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  · have F (k : Fin n) : w k*log (d k) =
        (if k=i then w i*t else 0)+(if k=j then w j*(log A-t) else 0) := by
      by_cases E : k=i <;> by_cases G : k=j <;>
        simp_all [d,Real.log_div,hA.ne',Real.exp_ne_zero]
    simp_rw [F]; rw [sum_add_distrib]; simp only [sum_ite_eq',mem_univ,ite_true]
    have E : w i*t+w j*(log A-t)=B+1 := by dsimp [t]; field_simp [sub_ne_zero.mpr h]; ring
    rw [E,abs_of_pos (by linarith)]; linarith
  · intro k hi hj; simp [d,hi,hj]

end MetaMathlibExt
