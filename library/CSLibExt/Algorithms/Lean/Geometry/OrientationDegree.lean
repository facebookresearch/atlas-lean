/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# The algebraic degree of planar orientation

The usual determinant is negative on strict right turns. Its negative therefore gives a
positive-sign test. To see why no polynomial of smaller total degree works, fix the first point
at the origin and put the other two on the coordinate axes. A polynomial of degree at most one
has equal sums at opposite corners of the resulting square, but only the mixed-sign corners
are right turns.

## References

* Bernd Gärtner and Michael Hoffmann, [*Computational Geometry*][cg], HS 2013 lecture notes,
  January 10, 2014, §5.4, Proposition 5.13 and Exercise 5.14, p. 57.

[cg]: https://ti.inf.ethz.ch/ew/courses/CG13/lecture/cg-2013.pdf
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

open MvPolynomial

/-- The six Cartesian coordinates of an ordered triple, in the order
$(p_x,p_y,q_x,q_y,r_x,r_y)$. -/
@[expose] def orientationCoords (p q r : ℝ × ℝ) : Fin 6 → ℝ :=
  ![p.1, p.2, q.1, q.2, r.1, r.2]

/-- The determinant $(q_x-p_x)(r_y-p_y)-(q_y-p_y)(r_x-p_x)$ as a polynomial
in the six Cartesian coordinates. -/
@[expose] noncomputable def orientationDet : MvPolynomial (Fin 6) ℝ :=
  (X 2 - X 0) * (X 5 - X 1) - (X 3 - X 1) * (X 4 - X 0)

/-- The determinant is the negative of the clockwise-positive direction. -/
theorem eval_orientationDet (p q r : ℝ × ℝ) :
    eval (orientationCoords p q r) orientationDet = -direction p q r := by
  simp [orientationDet, orientationCoords, direction, cross]
  ring

/-- A triple makes a strict right turn precisely when its determinant is negative. -/
theorem orientationDet_neg_iff (p q r : ℝ × ℝ) :
    eval (orientationCoords p q r) orientationDet < 0 ↔ 0 < direction p q r := by
  rw [eval_orientationDet, neg_lt_zero]

/-- No term of the orientation determinant has total degree greater than two. -/
theorem totalDegree_orientationDet_le : orientationDet.totalDegree ≤ 2 := by
  have linear (i j : Fin 6) : (X i - X j : MvPolynomial (Fin 6) ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  unfold orientationDet
  apply (totalDegree_sub _ _).trans
  exact max_le ((totalDegree_mul _ _).trans (add_le_add (linear 2 0) (linear 5 1)))
    ((totalDegree_mul _ _).trans (add_le_add (linear 3 1) (linear 4 0)))

-- Every supported monomial of degree at most one is constant or a scalar times one coordinate.
-- Thus evaluation preserves the equality of opposite-corner sums, including the constant term.
private theorem eval_add_eval_of_totalDegree_le_one (F : MvPolynomial (Fin 6) ℝ)
    (hF : F.totalDegree ≤ 1) (a b c d : Fin 6 → ℝ)
    (h : ∀ i, a i + b i = c i + d i) : eval a F + eval b F = eval c F + eval d F := by
  classical
  have expand (w : Fin 6 → ℝ) : eval w F = ∑ s ∈ F.support, eval w (monomial s (F.coeff s)) := by
    simpa only [map_sum] using congrArg (eval w) F.as_sum
  simp only [expand, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hz : s = 0
  · subst s
    simp
  have hpos : 0 < s.sum (fun _ e ↦ e) :=
    Finset.sum_pos (fun i hi ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      (Finsupp.support_nonempty_iff.mpr hz)
  have hle := (le_totalDegree hs).trans hF
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff s).mp (by omega)
  simp [eval_monomial, Finsupp.prod_single_index, ← mul_add, h]

/-- A polynomial classifies strict right turns if its value is positive exactly on
clockwise triples. Its value on a nonturn may be zero or negative. -/
@[expose] def ClassifiesRightTurns (F : MvPolynomial (Fin 6) ℝ) : Prop :=
  ∀ p q r : ℝ × ℝ, 0 < eval (orientationCoords p q r) F ↔ 0 < direction p q r

/-- The negative of the determinant is a positive-sign classifier for right turns. -/
theorem classifiesRightTurns_neg_orientationDet : ClassifiesRightTurns (-orientationDet) := by
  intro p q r
  simp [eval_orientationDet]

/-- Every positive-sign polynomial classifier of right turns in Cartesian coordinates has
at least total degree two. -/
theorem ClassifiesRightTurns.two_le_totalDegree {F : MvPolynomial (Fin 6) ℝ}
    (hF : ClassifiesRightTurns F) : 2 ≤ F.totalDegree := by
  by_contra! hlt
  let corner (x y : ℝ) := orientationCoords (0, 0) (x, 0) (0, y)
  have balance := eval_add_eval_of_totalDegree_le_one F (by omega)
    (corner 1 1) (corner (-1) (-1)) (corner 1 (-1)) (corner (-1) 1) (by
      intro i
      fin_cases i <;> norm_num [corner, orientationCoords])
  have sign (x y : ℝ) : 0 < eval (corner x y) F ↔ 0 < -(x * y) := by
    simpa [corner, direction, cross] using hF (0, 0) (x, 0) (0, y)
  have h₁ := sign 1 1
  have h₂ := sign (-1) (-1)
  have h₃ := sign 1 (-1)
  have h₄ := sign (-1) 1
  norm_num at h₁ h₂ h₃ h₄
  linarith

/-- The orientation determinant has total degree two. -/
theorem totalDegree_orientationDet : orientationDet.totalDegree = 2 := by
  exact totalDegree_orientationDet_le.antisymm (by
    simpa only [totalDegree_neg] using classifiesRightTurns_neg_orientationDet.two_le_totalDegree)

/-- **The orientation predicate has algebraic degree two.** For ordered triples of real points
in Cartesian coordinates, two is the least total degree of a polynomial that is positive
exactly on strict right turns. -/
theorem orientation_predicate_has_algebraic_degree_two :
    IsLeast (totalDegree '' {F : MvPolynomial (Fin 6) ℝ | ClassifiesRightTurns F}) 2 := by
  refine ⟨⟨-orientationDet, classifiesRightTurns_neg_orientationDet, ?_⟩, ?_⟩
  · rw [totalDegree_neg, totalDegree_orientationDet]
  · rintro _ ⟨F, hF, rfl⟩
    exact ClassifiesRightTurns.two_le_totalDegree hF

/-- **The orientation predicate has algebraic degree two.** With all six Cartesian
coordinates of three real points free, `orientationDet` has total degree two and evaluates
to `(q_x - p_x)(r_y - p_y) - (q_y - p_y)(r_x - p_x)`, the negative of `direction p q r`.
Its value is negative exactly on strict right turns. Collinear triples, including `p = q`,
are not strict right turns.

Two is the least total degree of a polynomial classifying this predicate, and no polynomial
of total degree at most one classifies it. `ClassifiesRightTurns` uses positive values for
right turns; negating a polynomial exchanges the positive and negative sign conventions
without changing its total degree.

Source: ETH Zürich, *Computational Geometry*, autumn 2013 lecture notes, Chapter 5, §5.4,
Proposition 5.13 and Exercise 5.14:
https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%205.pdf. -/
theorem orientation_algebraic_degree_two :
    orientationDet.totalDegree = 2 ∧
    (∀ p q r : ℝ × ℝ,
      eval (orientationCoords p q r) orientationDet =
          (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) ∧
      eval (orientationCoords p q r) orientationDet = -direction p q r ∧
      (eval (orientationCoords p q r) orientationDet < 0 ↔ 0 < direction p q r)) ∧
    (∀ F : MvPolynomial (Fin 6) ℝ, F.totalDegree ≤ 1 → ¬ ClassifiesRightTurns F) ∧
    IsLeast (totalDegree '' {F : MvPolynomial (Fin 6) ℝ | ClassifiesRightTurns F}) 2 := by
  refine ⟨totalDegree_orientationDet, fun p q r => ⟨?_, eval_orientationDet p q r,
    orientationDet_neg_iff p q r⟩, fun F hF hc => ?_,
    orientation_predicate_has_algebraic_degree_two⟩
  · rw [eval_orientationDet]
    simp only [direction, cross, Prod.fst_sub, Prod.snd_sub]
    ring
  · have := hc.two_le_totalDegree
    omega

end Cslib.Algorithms.Lean.Geometry
