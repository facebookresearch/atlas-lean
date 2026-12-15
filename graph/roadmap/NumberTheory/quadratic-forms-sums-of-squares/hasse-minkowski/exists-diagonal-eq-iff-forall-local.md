# Hasse–Minkowski theorem for representations by diagonal forms over $\mathbb{Q}$

Let
$a_1, \dots, a_n$ be nonzero rational numbers and let $c$ be a rational number. Then
$a_1 x_1^2 + \dots + a_n x_n^2 = c$ has a solution $x \in \mathbb{Q}^n$ if and only if it has a
solution $x \in \mathbb{R}^n$ and a solution $x \in \mathbb{Q}_p^n$ for every prime $p$.

The value $c = 0$ is allowed: then $x = 0$ is a solution over every field.

The proof applies `Rat.exists_diagonal_eq_zero_iff_forall_local` to
$-c z^2 + a_1 x_1^2 + \dots + a_n x_n^2$: a rational zero with $z \neq 0$ gives a solution, and a
zero with $z = 0$ is a nonzero zero of the form, which then takes every value
(`exists_sum_mul_sq_eq_of_isotropic`).

The statement follows from A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry*, MIT,
Fall 2013, Lecture 11, Theorem 11.12, p. 4, which is about representing $0$,
<https://math.mit.edu/classes/18.782/2013fa/LectureNotes11.pdf>, by the argument in the proof of
Lemma 10.2, Lecture 10, p. 1: a nondegenerate form that represents $0$ represents every element,
<https://math.mit.edu/classes/18.782/2013fa/LectureNotes10.pdf>.
