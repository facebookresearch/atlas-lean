# Cauchy's arm lemma on the sphere

Let $n \ge 3$ and let $X = [x_1 x_2 \dots x_n]$ and $X' = [x'_1 x'_2 \dots x'_n]$ be convex spherical polygons, each contained in an open hemisphere of the unit sphere $S^2 \subset \mathbb{R}^3$, with their vertices listed in cyclic order. Write $\lvert y z \rvert$ for the spherical (great-circle) distance and $\angle x_{i-1} x_i x_{i+1}$ for the interior angle of the polygon at $x_i$. Suppose that

$$
\lvert x_i x_{i+1} \rvert = \lvert x'_i x'_{i+1} \rvert \quad (1 \le i \le n - 1), \qquad \angle x_{i-1} x_i x_{i+1} \le \angle x'_{i-1} x'_i x'_{i+1} \quad (2 \le i \le n - 1).
$$

Then $\lvert x_1 x_n \rvert \le \lvert x'_1 x'_n \rvert$, with equality if and only if all the angle inequalities are equalities.

Opening the angles of a convex arm, while keeping its links rigid, moves its endpoints apart.

The proof is an induction on $n$ (Pak, §22.5) whose base case $n = 3$ is the spherical law of cosines: with two sides of a spherical triangle fixed, the third side increases strictly with the included angle.

## Expansion

Statement prerequisites:

None. Convex spherical polygons, spherical distances and interior angles are the notions of the statement.

Proof prerequisites:

- [Spherical law of cosines, general form](../spherical-geometry/spherical-law-of-cosines/spherical-law-of-cosines-general.md): the case $n = 3$.

## Remarks

The source's claims beyond the statement above. Pak, after the spherical statement of the arm lemma: the conclusion is the same for plane convex polygons $X$ and $X'$ whose corresponding edges have equal lengths and whose angles satisfy the inequalities (Lemma 22.3).

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, <https://www.math.ucla.edu/~pak/geompol8.pdf>, Lemma 22.3 (Arm lemma), stated for convex spherical polygons in the hemisphere $S^2_+$ and for plane convex polygons, with the proof of §22.5; the printed conclusion "$\lvert x_1 x_n \rvert \le \lvert x'_{n-1} x'_n \rvert$" is a misprint for $\lvert x_1 x_n \rvert \le \lvert x'_1 x'_n \rvert$, as its use in the proof of Theorem 22.2 and the end of the proof in §22.5 show. Pak states equality only if all the angle inequalities are equalities; the converse holds since equal side lengths and angles make the arms congruent. Pak attributes the lemma to Legendre and Cauchy and its first correct proof to Steinitz (§22.8).
