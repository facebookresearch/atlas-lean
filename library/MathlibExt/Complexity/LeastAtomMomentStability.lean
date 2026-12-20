/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset

/-- **Near saturation of the smallest-atom moment bound concentrates the second moment.**
Take a finite nonempty weighted score with atom weights at least $\lambda>0$, second
moment $E>0$ and fourth moment $Q$. Then $\lambda Q\le E^2$, with equality exactly when
the score is supported on one atom of weight $\lambda$. If $\lambda Q\ge(1-d)E^2$, one
atom carries at least $(1-d)E$ of the second moment. These homogeneous statements do not
require the weights to sum to one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 9.5, p. 249, gives the reciprocal-smallest-atom
fourth-moment bound for a discrete law. The finite weighted-score form, full equality
conditions, and quantitative concentration of the second moment near saturation are proved here;
with repeated score values the underlying atom bound need not equal the smallest output mass. -/
theorem least_atom_moment_stability {I : Type*} [Fintype I] [Nonempty I] (w x : I → ℝ)
    (l : ℝ) (hl : 0 < l) (hw : ∀ i, l ≤ w i) (pos : 0 < ∑ i, w i * x i ^ 2) :
    let E := ∑ i, w i * x i ^ 2
    let Q := ∑ i, w i * x i ^ 4
    l*Q ≤ E^2 ∧ (l*Q=E^2 ↔ ∃ j, w j=l ∧ ∀ i, i ≠ j → x i=0) ∧
      ∀ d : ℝ, (1-d)*E^2 ≤ l*Q → ∃ j, (1-d)*E ≤ w j*x j^2 := by
  classical
  intro E Q
  let a := fun i => w i*x i^2
  have wp i := hl.trans_le (hw i)
  have nn i : 0 ≤ a i := mul_nonneg (wp i).le (sq_nonneg _)
  obtain ⟨j,_,maxj⟩ := exists_max_image (univ : Finset I) a univ_nonempty
  have bound : l*Q ≤ a j*E := by
    dsimp only [Q,E]; rw [mul_sum,mul_sum]; apply sum_le_sum; intro i _
    calc l*(w i*x i^4) ≤ w i*(w i*x i^4) :=
           mul_le_mul_of_nonneg_right (hw i) (mul_nonneg (wp i).le (by positivity))
         _ = a i*a i := by dsimp [a]; ring
         _ ≤ a j*a i := mul_le_mul_of_nonneg_right (maxj i (mem_univ _)) (nn i)
  have le : a j ≤ E := single_le_sum (s := univ) (fun i _ => nn i) (mem_univ j)
  have collapse (k : I) (h : ∀ i, i≠k → x i=0) : E=w k*x k^2 ∧ Q=w k*x k^4 := by
    constructor <;> apply sum_eq_single k <;> first | intro i _ ne; simp [h i ne] | simp
  refine ⟨bound.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right le pos.le), ?_, ?_⟩
  · constructor
    · intro eq
      have ej : a j=E := le_antisymm le
        ((mul_le_mul_iff_left₀ pos).mp (by nlinarith only [eq,bound]))
      have rem := sum_erase_add (s := univ) a (mem_univ j)
      change (∑ i ∈ univ.erase j, a i)+a j=E at rem
      have zero := (sum_eq_zero_iff_of_nonneg fun i _ => nn i).mp
        (show (∑ i ∈ univ.erase j,a i)=0 by linarith)
      have onlyj i (ne : i≠j) : x i=0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
        (zero i (mem_erase.mpr ⟨ne,mem_univ _⟩))).resolve_left (wp i).ne')
      have atj := collapse j onlyj
      have nz : x j ≠ 0 := by
        intro bad; change 0 < E at pos; rw [atj.1,bad] at pos; norm_num at pos
      rw [atj.1,atj.2] at eq
      refine ⟨j,?_,onlyj⟩
      have cancel : (w j-l)*(w j*x j^4)=0 := by nlinarith only [eq]
      exact sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_right
        (mul_ne_zero (wp j).ne' (pow_ne_zero _ nz)))
    · rintro ⟨k,eq,h⟩; obtain ⟨e,q⟩ := collapse k h; rw [e,q,eq]; ring
  · intro d h; exact ⟨j,(mul_le_mul_iff_left₀ pos).mp (by nlinarith only [h,bound])⟩

end MathlibExt.Probability
