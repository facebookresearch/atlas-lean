/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **Exact excess distortion of unbiased rounding across a gap in the reconstruction grid.**
An unknown scalar $x$ lies between consecutive available levels $l<h$. Among randomized
grid reconstructions with mean $x$, the minimum squared error is $(x-l)(h-x)$. The excess
for any such distribution is the expectation of $(Y-l)(Y-h)$, which is nonnegative because
the open gap contains no level. Equality forces every positive-mass reconstruction to be
one of the two endpoints. The total mass at the upper endpoint is then $(x-l)/(h-l)$,
including when the input is itself an endpoint. Duplicate labels for a level are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1.1, pp. 477–478, examines squared error on a scalar grid. The
unbiased randomized optimum, excess identity and support characterization are proved here;
they concern a different constraint from deterministic nearest-level reconstruction.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unbiased_grid_distortion {I : Type*} [Fintype I] (y p : I → ℝ)
    (l h x : ℝ) (gap : l < h) (hx : x ∈ Set.Icc l h) (levels : ∀ i, y i ≤ l ∨ h ≤ y i)
    (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (mean : ∑ i, p i * y i = x) :
    let D := ∑ i, p i*(y i-x)^2
    let best := (x-l)*(h-x)
    let t := (x-l)/(h-l)
    D = best + ∑ i, p i*(y i-l)*(y i-h) ∧ best ≤ D ∧
      (D = best ↔ ∀ i, 0 < p i → y i = l ∨ y i = h) ∧
      (D = best → (∑ i, if y i = h then p i else 0) = t) ∧
      t ∈ Set.Icc (0 : ℝ) 1 ∧ (1-t)*l+t*h = x ∧ (1-t)*(l-x)^2+t*(h-x)^2 = best := by
  classical
  intro D best t
  have den : 0 < h-l := sub_pos.mpr gap
  have cell i : 0 ≤ p i*(y i-l)*(y i-h) := by
    rw [mul_assoc]; apply mul_nonneg (hp i); rcases levels i with u|u
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr u) (sub_nonpos.mpr (u.trans gap.le))
    · exact mul_nonneg (sub_nonneg.mpr (gap.le.trans u)) (sub_nonneg.mpr u)
  have atom i : p i*(y i-x)^2 = p i*(y i-l)*(y i-h) +
      (l+h-2*x)*(p i*y i) + (x^2-l*h)*p i := by ring
  have eq : D = best + ∑ i, p i*(y i-l)*(y i-h) := by
    dsimp only [D,best]; simp_rw [atom]; rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
      mean,mass]; ring
  have strict : D = best ↔ ∀ i, 0 < p i → y i=l ∨ y i=h := by
    constructor
    · intro e i pi; have z : ∑ i, p i*(y i-l)*(y i-h) = 0 := by linarith only [e,eq]
      have one := (sum_eq_zero_iff_of_nonneg (fun i _ => cell i)).mp z i (mem_univ _)
      rw [mul_assoc] at one; exact (mul_eq_zero.mp ((mul_eq_zero.mp one).resolve_left pi.ne')).imp
        sub_eq_zero.mp sub_eq_zero.mp
    · intro supp; rw [eq]; apply add_eq_left.mpr; apply sum_eq_zero; intro i _
      rcases (hp i).eq_or_lt with z|pos
      · simp [←z]
      · rcases supp i pos with e|e <;> simp [e]
  refine ⟨eq,by rw [eq]; exact le_add_of_nonneg_right (sum_nonneg (fun i _ => cell i)),strict,?_,
    ⟨div_nonneg (sub_nonneg.mpr hx.1) den.le,(div_le_one den).mpr (by linarith [hx.2])⟩,?_,?_⟩
  · intro e
    have row i : p i*y i = l*p i+(h-l)*(if y i=h then p i else 0) := by
      rcases (hp i).eq_or_lt with z|pos
      · simp [←z]
      · rcases strict.mp e i pos with u|u <;> simp [u,gap.ne] <;> ring
    simp_rw [row] at mean; rw [sum_add_distrib,←mul_sum,←mul_sum,mass,mul_one] at mean
    apply (eq_div_iff den.ne').mpr; linarith only [mean]
  · dsimp only [t]; field_simp [den.ne']; ring
  · dsimp only [t,best]; field_simp [den.ne']; ring

end InformationTheory
