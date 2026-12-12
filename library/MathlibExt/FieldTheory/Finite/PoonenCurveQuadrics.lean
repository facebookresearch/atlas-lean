/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The curve $X$ of Poonen's Lemma 2.3 as an intersection of two quadrics

In the proof of Lemma 2.3 of B. Poonen, "Characterizing integers among rational numbers with a
universal-existential formula", Amer. J. Math. 131 (2009), 675–682, the curve $X$ of
`MathlibExt.FieldTheory.Finite.SumsAsPointsOnACurve` lies, after one coordinate is eliminated, in
an intersection of two quadrics in $\mathbb{P}^3$. The source does not write the quadrics out; this
file gives them explicitly:

* for $q$ odd, `PoonenCurve.quadricsOdd` in the coordinates $(x_1 : y_1 : y_2 : z)$;
* for $q$ even, `PoonenCurve.quadricsEven` in the coordinates $(x_1 : x_2 : y_1 : z)$.

It proves that they are homogeneous of degree $2$, that on the chart $z = 1$ they cut out the
equations of $X$ with one coordinate eliminated (affine elimination lemmas, existential
equivalences), and that a $2 \times 2$ minor of the Jacobian matrix of the two equations on that
chart is nonzero where $y_1 y_2 \ne 0$. These lemmas do not state that $X$ is smooth or that the
elimination is a bijection of points; Poonen's smoothness claim is the geometric statement these
computations support. The definitions, the homogeneity lemmas and the first chart lemma hold over
any field; the labels "odd" and "even" name the source's two models.
Coordinates are indexed by `Fin 4`, and by `Fin 3` on the chart $z = 1$, in the order above.
-/

set_option autoImplicit false

@[expose] public section

open MvPolynomial

namespace PoonenCurve

variable {K : Type*} [Field K]

/-- **The two quadrics of $X$, for $q$ odd.** In $\mathbb{P}^3$ with coordinates
$(x_1 : y_1 : y_2 : z)$ (indices $0, 1, 2, 3$), the quadrics
$$Q_1 = x_1^2 - cy_1^2 - z^2, \qquad Q_2 = (az/2 - x_1)^2 - cy_2^2 - z^2,$$
the homogenizations of $x_1^2 - cy_1^2 = 1$ and $x_2^2 - cy_2^2 = 1$ after the substitution
$x_2 = a/2 - x_1$ from $2x_1 + 2x_2 = a$.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"Eliminating $x_2$ shows that the projective closure $\overline{X}$ of $X$ is a geometrically
integral intersection of two quadrics in $\mathbb{P}^3$". -/
noncomputable def quadricsOdd (c a : K) : Fin 2 → MvPolynomial (Fin 4) K :=
  ![X 0 ^ 2 - C c * X 1 ^ 2 - X 3 ^ 2, (C (a / 2) * X 3 - X 0) ^ 2 - C c * X 2 ^ 2 - X 3 ^ 2]

/-- **The two quadrics of $X$, for $q$ even.** In $\mathbb{P}^3$ with coordinates
$(x_1 : x_2 : y_1 : z)$ (indices $0, 1, 2, 3$), the quadrics
$$x_1^2 + x_1y_1 + cy_1^2 + z^2, \qquad x_2^2 + x_2(az + y_1) + c(az + y_1)^2 + z^2,$$
the homogenizations of $x_1^2 + x_1y_1 + cy_1^2 = 1$ and $x_2^2 + x_2y_2 + cy_2^2 = 1$ after the
substitution $y_2 = a + y_1$ from $y_1 + y_2 = a$ (in characteristic $2$, where $-1 = 1$).

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"we seek an $\mathbb{F}_q$-point on the curve $X$ defined by $x_1^2 + x_1y_1 + cy_1^2 = 1$,
$x_2^2 + x_2y_2 + cy_2^2 = 1$, $y_1 + y_2 = a$, $y_1, y_2 \ne 0$. The geometric properties of $X$
are the same as in the odd $q$ case." -/
noncomputable def quadricsEven (c a : K) : Fin 2 → MvPolynomial (Fin 4) K :=
  ![X 0 ^ 2 + X 0 * X 2 + C c * X 2 ^ 2 + X 3 ^ 2,
    X 1 ^ 2 + X 1 * (C a * X 3 + X 2) + C c * (C a * X 3 + X 2) ^ 2 + X 3 ^ 2]

-- The square of a linear form is homogeneous of degree `2`.
private theorem isHomogeneous_sq {φ : MvPolynomial (Fin 4) K} (h : φ.IsHomogeneous 1) :
    (φ ^ 2).IsHomogeneous 2 := by
  simpa using h.pow 2

/-- **The equations of $X$ are quadrics, for $q$ odd:** each `PoonenCurve.quadricsOdd c a i` is
homogeneous of degree $2$.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"an intersection of two quadrics in $\mathbb{P}^3$". -/
theorem isHomogeneous_quadricsOdd (c a : K) (i : Fin 2) :
    (quadricsOdd c a i).IsHomogeneous 2 := by
  have hX := isHomogeneous_X K (σ := Fin 4)
  fin_cases i
  · exact ((isHomogeneous_sq (hX 0)).sub ((isHomogeneous_sq (hX 1)).C_mul c)).sub
      (isHomogeneous_sq (hX 3))
  · exact ((isHomogeneous_sq (((hX 3).C_mul (a / 2)).sub (hX 0))).sub
      ((isHomogeneous_sq (hX 2)).C_mul c)).sub (isHomogeneous_sq (hX 3))

/-- **The equations of $X$ are quadrics, for $q$ even:** each `PoonenCurve.quadricsEven c a i` is
homogeneous of degree $2$.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"The geometric properties of $X$ are the same as in the odd $q$ case." -/
theorem isHomogeneous_quadricsEven (c a : K) (i : Fin 2) :
    (quadricsEven c a i).IsHomogeneous 2 := by
  have hX := isHomogeneous_X K (σ := Fin 4)
  have hL := ((hX 3).C_mul a).add (hX 2)
  fin_cases i
  · exact (((isHomogeneous_sq (hX 0)).add ((hX 0).mul (hX 2))).add
      ((isHomogeneous_sq (hX 2)).C_mul c)).add (isHomogeneous_sq (hX 3))
  · exact (((isHomogeneous_sq (hX 1)).add ((hX 1).mul hL)).add
      ((isHomogeneous_sq hL).C_mul c)).add (isHomogeneous_sq (hX 3))

/-- **The chart $z = 1$, for $q$ odd.** Both quadrics `PoonenCurve.quadricsOdd c a` vanish at
$(x_1 : y_1 : y_2 : 1)$ if and only if $x_1^2 - cy_1^2 = 1$ and $(a/2 - x_1)^2 - cy_2^2 = 1$: the
equations of $X$ with $x_2 = a/2 - x_1$ eliminated.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"Eliminating $x_2$ shows that the projective closure $\overline{X}$ of $X$ is a geometrically
integral intersection of two quadrics in $\mathbb{P}^3$". -/
theorem eval_quadricsOdd_eq_zero_iff (c a x₁ y₁ y₂ : K) :
    (∀ i, eval ![x₁, y₁, y₂, 1] (quadricsOdd c a i) = 0) ↔
      x₁ ^ 2 - c * y₁ ^ 2 = 1 ∧ (a / 2 - x₁) ^ 2 - c * y₂ ^ 2 = 1 := by
  simp [Fin.forall_fin_two, quadricsOdd, sub_eq_zero]

/-- **Affine elimination of $x_2$, for $q$ odd.** If $2 \ne 0$ in $K$, both quadrics
`PoonenCurve.quadricsOdd c a` vanish at $(x_1 : y_1 : y_2 : 1)$ if and only if some $x_2 \in K$
satisfies $x_1^2 - cy_1^2 = 1$, $x_2^2 - cy_2^2 = 1$ and $2x_1 + 2x_2 = a$.

This lemma states only this existential equivalence; it does not state that the points of $X$
(these equations and $y_1, y_2 \ne 0$) correspond bijectively to points of the quadrics.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"$x_1^2 - cy_1^2 = 1$, $x_2^2 - cy_2^2 = 1$, $2x_1 + 2x_2 = a$, $y_1, y_2 \ne 0$. These
conditions define a smooth curve $X$ in $\mathbb{A}^4$. Eliminating $x_2$ shows that the
projective closure $\overline{X}$ of $X$ is a geometrically integral intersection of two quadrics
in $\mathbb{P}^3$". -/
theorem eval_quadricsOdd_eq_zero_iff_exists (hK : ringChar K ≠ 2) (c a x₁ y₁ y₂ : K) :
    (∀ i, eval ![x₁, y₁, y₂, 1] (quadricsOdd c a i) = 0) ↔
      ∃ x₂ : K, x₁ ^ 2 - c * y₁ ^ 2 = 1 ∧ x₂ ^ 2 - c * y₂ ^ 2 = 1 ∧ 2 * x₁ + 2 * x₂ = a := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  rw [eval_quadricsOdd_eq_zero_iff]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨a / 2 - x₁, h₁, h₂, by field_simp; ring⟩, ?_⟩
  rintro ⟨x₂, h₁, h₂, hx⟩
  obtain rfl : x₂ = a / 2 - x₁ := by
    rw [eq_sub_iff_add_eq, eq_div_iff h2]
    linear_combination hx
  exact ⟨h₁, h₂⟩

-- In characteristic `2`, `2 = 0`.
private theorem two_eq_zero (hK : ringChar K = 2) : (2 : K) = 0 := by
  have h := ringChar.Nat.cast_ringChar (R := K)
  rwa [hK, Nat.cast_ofNat] at h

/-- **Affine elimination of $y_2$, for $q$ even.** In characteristic $2$, both quadrics
`PoonenCurve.quadricsEven c a` vanish at $(x_1 : x_2 : y_1 : 1)$ if and only if some $y_2 \in K$
satisfies $x_1^2 + x_1y_1 + cy_1^2 = 1$, $x_2^2 + x_2y_2 + cy_2^2 = 1$ and $y_1 + y_2 = a$.

This lemma states only this existential equivalence; it does not state that the points of $X$
(these equations and $y_1, y_2 \ne 0$) correspond bijectively to points of the quadrics.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"the curve $X$ defined by $x_1^2 + x_1y_1 + cy_1^2 = 1$, $x_2^2 + x_2y_2 + cy_2^2 = 1$,
$y_1 + y_2 = a$, $y_1, y_2 \ne 0$. The geometric properties of $X$ are the same as in the odd $q$
case." -/
theorem eval_quadricsEven_eq_zero_iff (hK : ringChar K = 2) (c a x₁ x₂ y₁ : K) :
    (∀ i, eval ![x₁, x₂, y₁, 1] (quadricsEven c a i) = 0) ↔
      ∃ y₂ : K, x₁ ^ 2 + x₁ * y₁ + c * y₁ ^ 2 = 1 ∧ x₂ ^ 2 + x₂ * y₂ + c * y₂ ^ 2 = 1 ∧
        y₁ + y₂ = a := by
  have h2 := two_eq_zero hK
  have h1 : ∀ t : K, t + 1 = 0 ↔ t = 1 := fun t =>
    ⟨fun h => by linear_combination h - h2, fun h => by linear_combination h + h2⟩
  simp only [Fin.forall_fin_two, quadricsEven]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_pow, eval_X,
    map_mul, eval_C, Matrix.cons_val, one_pow, mul_one, h1]
  refine ⟨fun ⟨e₁, e₂⟩ => ⟨a + y₁, e₁, by linear_combination e₂, by linear_combination y₁ * h2⟩,
    ?_⟩
  rintro ⟨y₂, e₁, e₂, hy⟩
  obtain rfl : y₂ = a + y₁ := by linear_combination hy - y₁ * h2
  exact ⟨e₁, by linear_combination e₂⟩

/-- **A nonzero Jacobian minor on the chart $z = 1$, for $q$ odd.** Let
$f_1 = x_1^2 - cy_1^2 - 1$ and $f_2 = (a/2 - x_1)^2 - cy_2^2 - 1$ be the quadrics
`PoonenCurve.quadricsOdd c a` on the chart $z = 1$, in the variables $(x_1, y_1, y_2)$
(indices $0, 1, 2$). If $2 \ne 0$ in $K$ and
$c \ne 0$, then at every point with $y_1y_2 \ne 0$ the $2 \times 2$ minor
$$\det \begin{pmatrix} \partial f_1/\partial y_1 & \partial f_1/\partial y_2 \\
\partial f_2/\partial y_1 & \partial f_2/\partial y_2 \end{pmatrix}$$
of the Jacobian matrix is nonzero (in the proof it computes to $4c^2y_1y_2$).

The lemma states only that this determinant is nonzero; it does not mention curve membership,
the rank of the Jacobian matrix or smoothness, which is Poonen's geometric claim below.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"These conditions define a smooth curve $X$ in $\mathbb{A}^4$." The source leaves the Jacobian
computation behind this claim to the reader. -/
theorem jacobian_minor_quadricsOdd_ne_zero (hK : ringChar K ≠ 2) {c : K} (hc : c ≠ 0) (a : K)
    {x₁ y₁ y₂ : K} (hy : y₁ * y₂ ≠ 0) :
    (Matrix.of fun i j : Fin 2 => eval ![x₁, y₁, y₂]
      (pderiv (![1, 2] j) (bind₁ ![X 0, X 1, X 2, 1] (quadricsOdd c a i)))).det ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  rw [Matrix.det_fin_two]
  convert_to 4 * c ^ 2 * (y₁ * y₂) ≠ 0 using 2
  · simp [quadricsOdd]
    ring
  · exact mul_ne_zero (mul_ne_zero (by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2)
      (pow_ne_zero 2 hc)) hy

/-- **A nonzero Jacobian minor on the chart $z = 1$, for $q$ even.** Let
$f_1 = x_1^2 + x_1y_1 + cy_1^2 + 1$ and $f_2 = x_2^2 + x_2(a + y_1) + c(a + y_1)^2 + 1$ be the
quadrics `PoonenCurve.quadricsEven c a` on the chart $z = 1$, in the variables $(x_1, x_2, y_1)$
(indices $0, 1, 2$). In characteristic $2$, at every point with $y_1y_2 \ne 0$, where
$y_2 = a + y_1$, the $2 \times 2$ minor
$$\det \begin{pmatrix} \partial f_1/\partial x_1 & \partial f_1/\partial x_2 \\
\partial f_2/\partial x_1 & \partial f_2/\partial x_2 \end{pmatrix}$$
of the Jacobian matrix is nonzero (in the proof it computes to $y_1(a + y_1)$).

The lemma states only that this determinant is nonzero; it does not mention curve membership,
the rank of the Jacobian matrix or smoothness, which is Poonen's geometric claim below.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"The geometric properties of $X$ are the same as in the odd $q$ case", among them that $X$ is
smooth. The source leaves the Jacobian computation behind this claim to the reader. -/
theorem jacobian_minor_quadricsEven_ne_zero (hK : ringChar K = 2) (c a : K) {x₁ x₂ y₁ : K}
    (hy : y₁ * (a + y₁) ≠ 0) :
    (Matrix.of fun i j : Fin 2 => eval ![x₁, x₂, y₁]
      (pderiv (![0, 1] j) (bind₁ ![X 0, X 1, X 2, 1] (quadricsEven c a i)))).det ≠ 0 := by
  have h2 := two_eq_zero hK
  rw [Matrix.det_fin_two]
  convert_to y₁ * (a + y₁) ≠ 0 using 2
  · simp [quadricsEven]
    linear_combination (x₁ * (2 * x₂ + a + y₁) + y₁ * x₂) * h2
  · exact hy

end PoonenCurve
