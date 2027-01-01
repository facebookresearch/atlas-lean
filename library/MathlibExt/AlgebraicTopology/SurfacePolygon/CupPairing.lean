/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SurfacePolygon.Cohomology
import Mathlib.Tactic.Ring

/-!
# The cup pairing of the orientable surface polygon

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  Example 3.7, pp. 207–208. Page numbers here are those of that edition.
-/

public noncomputable section

namespace AlgebraicTopology.SurfacePolygon

variable (g : ℕ) [NeZero g]

-- The front edge omits the last vertex; the back edge omits the first.
@[expose] def triangleCup (u v : Edge g → ℤ) (t : Triangle g) : ℤ :=
  u (faces t 2) * v (faces t 0)

omit [NeZero g] in
lemma triangleCup_on_simplex (u v : Edge g → ℤ) (s : Simplex g 2) :
    triangleCup g u v (triangles s) =
      u (edges ((model g).δ 2 s)) * v (edges ((model g).δ 0 s)) := by
  obtain ⟨t, rfl⟩ := triangles.symm.surjective s
  rw [Equiv.apply_symm_apply, triangle_face, triangle_face]
  rfl

omit [NeZero g] in
private lemma blockCup (u v : Cocycles g) (j : Fin g) :
    blockValue g (triangleCup g u.val v.val) j =
      u.val (.a j) * v.val (.b j) - u.val (.b j) * v.val (.a j) := by
  obtain ⟨h₁, _, h₃, h₄⟩ := cocycle_on_handle g u j
  change u.val (.ray j 0) * v.val (.a j) + u.val (.ray j 1) * v.val (.b j) -
    u.val (.ray j 3) * v.val (.a j) - u.val (.ray (finRotate g j) 0) * v.val (.b j) = _
  dsimp only at h₁ h₃ h₄
  rw [h₁, h₃, h₄]
  ring

private def determinant (p q : Periods g) : ℤ := ∑ j, (p.1 j * q.2 j - p.2 j * q.1 j)

private lemma totalCup (u v : Cocycles g) :
    orientationCoordinate g (classTwo g (triangleCup g u.val v.val)) =
      determinant g (firstCoordinate g (classOne g u)) (firstCoordinate g (classOne g v)) := by
  rw [orientationCoordinate_class, firstCoordinate_class, firstCoordinate_class]
  exact Finset.sum_congr rfl fun j _ => blockCup g u v j

/-- **Integral cup product on one-dimensional classes of the orientable surface polygon.**
For the coned commutator polygon of genus $g$, two integral degree-one cocycles give a
degree-two class by multiplying their values on the front and back edges of each ordered
triangle, respectively. This class depends only on the two degree-one cohomology classes.
No positivity assumption on $g$ is needed: for $g=0$ the model has no triangles and the
degree-two group is trivial. The cited closed-surface cup product is the special case
$g\geq1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.7, pp. 207–208 (the case $g\geq1$). -/
def cup (a b : HOne g) : HTwo g :=
  Quotient.liftOn₂' a b (fun u v : Cocycles g => classTwo g (triangleCup g u.val v.val)) (by
    intro u v u' v' hu hv
    rcases Nat.eq_zero_or_pos g with hg | hg
    · -- Genus `0`: there are no triangles, so the two classes agree.
      congr 1
      funext t
      exact absurd t.1.isLt (by omega)
    have : NeZero g := ⟨hg.ne'⟩
    have eu : classOne g u = classOne g u' := Quotient.sound' hu
    have ev : classOne g v = classOne g v' := Quotient.sound' hv
    apply (orientationCoordinate g).injective
    exact (totalCup g u v).trans <|
      (congrArg₂ (fun p q : HOne g => determinant g (firstCoordinate g p) (firstCoordinate g q))
        eu ev).trans (totalCup g u' v').symm)

omit [NeZero g] in
lemma cup_class (u v : Cocycles g) :
    cup g (classOne g u) (classOne g v) = classTwo g (triangleCup g u.val v.val) := by rfl

/-- **The cup pairing is the sum of the handle determinants.**
Let $u,v$ be integral first cohomology classes of the positive-genus orientable surface
polygon. Write $(x_j,y_j)$ and $(x'_j,y'_j)$ for their respective periods on the two
oriented loops of handle $j$. The orientation coordinate of $u\smile v$ is
$\sum_j (x_j y'_j-y_j x'_j)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.7, pp. 207–208, for the products on the period basis;
the coordinate formula is their bilinear extension. -/
theorem cup_coordinate (a b : HOne g) : orientationCoordinate g (cup g a b) =
    ∑ j, ((firstCoordinate g a).1 j * (firstCoordinate g b).2 j -
      (firstCoordinate g a).2 j * (firstCoordinate g b).1 j) := by
  refine Quotient.inductionOn₂' a b (fun u v => ?_)
  exact totalCup g u v

abbrev alpha (i : Fin g) := (firstCoordinate g).symm (Pi.single i 1, 0)
abbrev beta (i : Fin g) := (firstCoordinate g).symm (0, Pi.single i 1)
abbrev orientation := (orientationCoordinate g).symm 1

/-- **Cup-product table on the standard handle basis.**
Let $\alpha_i,\beta_i$ denote the integral classes dual to the oriented loops $a_i,b_i$ in
the genus-$g$ commutator polygon, $g\geq1$, and $\gamma$ its positive orientation class.
The product $\alpha_i\smile\beta_j$ is $\gamma$ for $i=j$ and zero otherwise. The reversed
product is its negative, and the products of two $\alpha$'s or two $\beta$'s vanish.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.7, pp. 207–208. -/
theorem cup_basis (i j : Fin g) :
    cup g (alpha g i) (beta g j) = (if i = j then orientation g else 0) ∧
    cup g (beta g j) (alpha g i) = -cup g (alpha g i) (beta g j) ∧
    cup g (alpha g i) (alpha g j) = 0 ∧ cup g (beta g i) (beta g j) = 0 := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply (orientationCoordinate g).injective
  · split_ifs with h
    · subst j
      simp [cup_coordinate, alpha, beta, orientation, Pi.single_apply]
    · simp [cup_coordinate, alpha, beta, Pi.single_apply, Ne.symm h]
  · simp [cup_coordinate, alpha, beta, mul_comm, Finset.sum_neg_distrib]
  · simp [cup_coordinate, alpha]
  · simp [cup_coordinate, beta]

end AlgebraicTopology.SurfacePolygon
