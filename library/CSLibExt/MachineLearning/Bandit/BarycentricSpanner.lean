/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Pi

/-!
# Barycentric spanners: points of largest determinant give coefficients at most one

**Question.** A learner who plays points of a finite set $S \subseteq \mathbb{R}^d$ wants $d$ of
them from which every point of $S$ is a combination with small coefficients, so that exploring
these $d$ points informs about all of $S$. Which $d$ points?

A family $b_1, \dots, b_d$ of points of $S$ is a $C$-spanner of $S$ when every $x \in S$ is
$\sum_a c_a b_a$ with $|c_a| \le C$ for every $a$; a barycentric spanner is a $1$-spanner.

* `IsSpanner`: the definition.
* `isSpanner_of_swap`: if the determinant of $b_1, \dots, b_d$ is not $0$ and no exchange of one
  point for a point of $S$ raises its absolute value by more than the factor $C$, the points form a
  $C$-spanner.
* `exists_forall_abs_det_le`, `isSpanner_one_of_forall_abs_det_le`: if $S$ spans $\mathbb{R}^d$,
  some $d$ points of $S$ have the largest absolute determinant, and every such choice is a
  barycentric spanner.

**Reading.** The first result lets a search stop when no exchange gains more than the factor $C$;
the second shows that barycentric spanners exist for every finite set that spans the space.

## References

* B. Awerbuch and R. D. Kleinberg, *Adaptive routing with end-to-end feedback: distributed
  learning and geometric approaches*, ACM Symposium on Theory of Computing (STOC 2004), 45–53.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.BarycentricSpanner

open Matrix

variable {d : ℕ}

/-- **Spanner of a finite set.** For a real number $C$, a finite set $S$ of points of
$\mathbb{R}^d$ and $d$ points $b_1, \dots, b_d$, the points form a $C$-spanner of $S$ when they lie
in $S$ and every point $x$ of $S$ is $\sum_a c_a b_a$ with $|c_a| \le C$ for every $a$. A
barycentric spanner is a $1$-spanner.

Source: B. Awerbuch and R. D. Kleinberg, *Adaptive routing with end-to-end feedback: distributed
learning and geometric approaches*, STOC 2004. -/
def IsSpanner (C : ℝ) (S : Finset (Fin d → ℝ)) (B : Fin d → Fin d → ℝ) : Prop :=
  (∀ a, B a ∈ S) ∧ ∀ x ∈ S, ∃ c : Fin d → ℝ, x = ∑ a, c a • B a ∧ ∀ a, |c a| ≤ C

-- Cramer's rule for points: a point is the combination of `d` points of nonzero determinant with
-- coefficients the determinants after one exchange, divided by their determinant.
private theorem eq_sum_cramer (B : Fin d → Fin d → ℝ) (hdet : (Matrix.of B).det ≠ 0)
    (x : Fin d → ℝ) :
    x = ∑ a, ((Matrix.of (Function.update B a x)).det / (Matrix.of B).det) • B a := by
  set A : Matrix (Fin d) (Fin d) ℝ := (Matrix.of B)ᵀ
  have hA : A.det = (Matrix.of B).det := det_transpose _
  have hc : ∀ a, A.cramer x a = (Matrix.of (Function.update B a x)).det := fun a => by
    rw [cramer_apply, updateCol_transpose, det_transpose]
    rfl
  have h := mulVec_cramer A x
  ext i
  have hi : ∑ a, B a i * A.cramer x a = (Matrix.of B).det * x i := by
    have := congrFun h i
    rw [Pi.smul_apply, smul_eq_mul, hA] at this
    rw [← this]
    rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hc]
  rw [show ∑ a, A.cramer x a / (Matrix.of B).det * B a i =
      (∑ a, B a i * A.cramer x a) / (Matrix.of B).det by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by ring, hi]
  field_simp

/-- **If d points of a finite set have a nonzero determinant and no exchange of one point raises
its absolute value by more than the factor C, they form a C-spanner.** Let $d \ge 0$, let $S$ be a
finite set of points of $\mathbb{R}^d$ and $b_1, \dots, b_d$ points of $S$ whose determinant
$\det(b)$ is not $0$. Suppose that for every $a$ and every $x \in S$, replacing $b_a$ by $x$ gives
a determinant of absolute value at most $C |\det(b)|$. Then $b_1, \dots, b_d$ form a $C$-spanner
of $S$. No condition on $C$ is needed: for $d \ge 1$, exchanging a point for itself gives $C \ge 1$,
and for $d = 0$ there are no coefficients to bound.

Source: B. Awerbuch and R. D. Kleinberg, *Adaptive routing with end-to-end feedback: distributed
learning and geometric approaches*, STOC 2004, in substance. -/
theorem isSpanner_of_swap {C : ℝ} {S : Finset (Fin d → ℝ)} {B : Fin d → Fin d → ℝ}
    (hB : ∀ a, B a ∈ S) (hdet : (Matrix.of B).det ≠ 0)
    (hswap : ∀ a, ∀ x ∈ S,
      |(Matrix.of (Function.update B a x)).det| ≤ C * |(Matrix.of B).det|) :
    IsSpanner C S B := by
  refine ⟨hB, fun x hx => ⟨_, eq_sum_cramer B hdet x, fun a => ?_⟩⟩
  rw [abs_div, div_le_iff₀ (abs_pos.2 hdet)]
  exact hswap a x hx

/-- **Some d points of a finite set that spans ℝ^d have the largest absolute determinant, and it is
not 0.** Let $d \ge 0$ and let $S$ be a finite set of points of $\mathbb{R}^d$ that spans
$\mathbb{R}^d$. Then there are points $b_1, \dots, b_d$ of $S$ whose determinant has the largest
absolute value among all choices of $d$ points of $S$, and this determinant is not $0$.

Source: B. Awerbuch and R. D. Kleinberg, *Adaptive routing with end-to-end feedback: distributed
learning and geometric approaches*, STOC 2004, in substance. -/
theorem exists_forall_abs_det_le {S : Finset (Fin d → ℝ)}
    (hS : Submodule.span ℝ (S : Set (Fin d → ℝ)) = ⊤) :
    ∃ B : Fin d → Fin d → ℝ, (∀ a, B a ∈ S) ∧ (Matrix.of B).det ≠ 0 ∧
      ∀ B' : Fin d → Fin d → ℝ, (∀ a, B' a ∈ S) → |(Matrix.of B').det| ≤ |(Matrix.of B).det| := by
  classical
  -- `d` linearly independent points of `S`
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℝ (S : Set (Fin d → ℝ))
  have hbfin : b.Finite := S.finite_toSet.subset hbS
  let _ : Fintype b := hbfin.fintype
  have hcard : Fintype.card b = d := by
    have h := linearIndependent_iff_card_eq_finrank_span.1 hli
    rw [h, Set.finrank, Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan, hS, finrank_top,
      Module.finrank_fin_fun]
  let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  let B₀ : Fin d → Fin d → ℝ := fun a => (e a : Fin d → ℝ)
  have hB₀S : ∀ a, B₀ a ∈ S := fun a => hbS (e a).2
  have hB₀ : (Matrix.of B₀).det ≠ 0 := by
    have hli' : LinearIndependent ℝ B₀ := hli.comp e e.injective
    have hu : IsUnit (Matrix.of B₀) := linearIndependent_row_iff_isUnit.1 hli'
    exact ((isUnit_iff_isUnit_det _).1 hu).ne_zero
  -- the largest absolute determinant over the finitely many choices
  have : Nonempty (Fin d → S) := ⟨fun a => ⟨B₀ a, hB₀S a⟩⟩
  obtain ⟨M, hM⟩ := Finite.exists_max fun B : Fin d → S =>
    |(Matrix.of fun a => (B a : Fin d → ℝ)).det|
  refine ⟨fun a => (M a : Fin d → ℝ), fun a => (M a).2, fun h0 => ?_, fun B' hB' => ?_⟩
  · have := hM fun a => ⟨B₀ a, hB₀S a⟩
    simp only [h0, abs_zero] at this
    exact hB₀ (abs_nonpos_iff.1 this)
  · exact hM fun a => ⟨B' a, hB' a⟩

/-- **d points of a finite set that spans ℝ^d with the largest absolute determinant form a
barycentric spanner.** Let $d \ge 0$, let $S$ be a finite set of points of $\mathbb{R}^d$ that spans
$\mathbb{R}^d$, and let $b_1, \dots, b_d$ be points of $S$ whose determinant has the largest
absolute value among all choices of $d$ points of $S$. Then every point of $S$ is $\sum_a c_a b_a$
with $|c_a| \le 1$ for every $a$.

Source: B. Awerbuch and R. D. Kleinberg, *Adaptive routing with end-to-end feedback: distributed
learning and geometric approaches*, STOC 2004, in substance. -/
theorem isSpanner_one_of_forall_abs_det_le {S : Finset (Fin d → ℝ)}
    (hS : Submodule.span ℝ (S : Set (Fin d → ℝ)) = ⊤) {B : Fin d → Fin d → ℝ}
    (hB : ∀ a, B a ∈ S)
    (hmax : ∀ B' : Fin d → Fin d → ℝ, (∀ a, B' a ∈ S) →
      |(Matrix.of B').det| ≤ |(Matrix.of B).det|) :
    IsSpanner 1 S B := by
  classical
  obtain ⟨B₀, hB₀S, hB₀, -⟩ := exists_forall_abs_det_le hS
  have hdet : (Matrix.of B).det ≠ 0 := fun h0 => by
    have := hmax B₀ hB₀S
    rw [h0, abs_zero] at this
    exact hB₀ (abs_nonpos_iff.1 this)
  refine isSpanner_of_swap hB hdet fun a x hx => ?_
  rw [one_mul]
  refine hmax _ fun a' => ?_
  rcases eq_or_ne a' a with rfl | h
  · rw [Function.update_self]; exact hx
  · rw [Function.update_of_ne h]; exact hB a'

end Cslib.MachineLearning.Bandit.BarycentricSpanner
