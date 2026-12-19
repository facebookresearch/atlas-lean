# Hilbert's eleventh problem: the Hasse–Minkowski theorem

A nondegenerate quadratic form with coefficients in a number field $K$ has a nonzero zero over $K$ if and only if it has a nonzero zero over the completion $K_v$ at every place $v$ of $K$. Equivalently, it represents a given nonzero element of $K$ over $K$ if and only if it represents it over every $K_v$. Two nondegenerate quadratic forms over $K$ are, moreover, [equivalent over $K$ if and only if they are equivalent over every $K_v$](hasse-minkowski-equivalence-over-number-fields.md). This is the Hasse–Minkowski theorem, proved by Hasse over $\mathbb{Q}$ in 1923 and over every number field in 1924.

Hilbert asked for a theory of quadratic forms in any number of variables with any algebraic numbers as coefficients, and in particular for the solution of a quadratic equation with algebraic coefficients in integral or fractional numbers of the field of the coefficients (Problem 11, p. 458). The standard modern reading takes the part about fractional numbers as the classification of quadratic forms over a number field, that is, the questions of solutions and of equivalence over the field, and the theorem answers it. The same questions over the ring of integers are harder and have no answer of this form: forms that are equivalent over every completion of the ring need not be equivalent over the ring.

On the pages of this card about $\mathbb{Q}$, a place of $\mathbb{Q}$ is a prime $p$ or $\infty$, with $\mathbb{Q}_\infty = \mathbb{R}$, and $\langle a_1, \dots, a_n \rangle$ is the form $a_1 x_1^2 + \dots + a_n x_n^2$.

## Idea

Whether $x^2 + y^2 = 3 z^2$ has a nonzero rational solution can be decided without searching: there is none, because the equation has no solution modulo $9$ in integers that are not all divisible by $3$, and so no nonzero solution in the $3$-adic numbers. The theorem says that this is the only kind of obstruction. A rational quadratic form has a nonzero rational zero as soon as it has a real one and a $p$-adic one for every prime $p$, and only finitely many primes need to be looked at. Minkowski had classified rational forms up to equivalence by invariants attached to the primes. Hasse turned this into the statement that the field $K$ and the family of its completions $K_v$ know the same thing about quadratic forms, the first local-global principle.

The proof over $\mathbb{Q}$, given on the pages below, brings the form to diagonal shape and treats two, three and four variables in turn before an induction. The case of three variables is a statement about the Hilbert symbol, and the passage to four uses Dirichlet's theorem on primes in arithmetic progressions. The theorem for representations follows from the theorem for zeros.

## Statements

- [Hasse–Minkowski theorem over number fields](hasse-minkowski-over-number-fields.md)
- [Hasse–Minkowski theorem for equivalence over number fields](hasse-minkowski-equivalence-over-number-fields.md): the statement on equivalence of forms
- [Hasse–Minkowski theorem for zeros of rational quadratic forms](hasse-minkowski-for-zero.md): the case $K = \mathbb{Q}$ of the statement on zeros
- [Hasse–Minkowski theorem for representations of rationals](hasse-minkowski-for-representations.md): the case $K = \mathbb{Q}$ of the statement on representations
- [Hasse–Minkowski theorem for diagonal forms over $\mathbb{Q}$](exists-diagonal-eq-zero-iff-forall-local.md): the statement on zeros for diagonal forms, to which the general one reduces
- [Hasse–Minkowski theorem for representations by diagonal forms over $\mathbb{Q}$](exists-diagonal-eq-iff-forall-local.md): the statement on representations for diagonal forms
- [Hasse–Minkowski theorem for diagonal binary forms over $\mathbb{Q}$](binary-case.md): the step for two variables
- [Hasse–Minkowski theorem for diagonal ternary forms over `ℚ`](exists-ternary-eq-zero-of-forall-local.md): the step for three variables
- [Hasse–Minkowski theorem for diagonal quaternary forms over `ℚ`](exists-quaternary-eq-zero-of-forall-loca.md): the step for four variables
- [Hasse–Minkowski theorem in rank at least five, from the two ranks below](inductive-step-rank-five.md): the induction
- [A rational number in prescribed square classes at finitely many places](exists-mem-square-class.md): used in the step for four variables
- [Square classes in a completion of `ℚ` are open](is-open-square-class.md): used in the induction

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 11, p. 458. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- H. Hasse, *Über die Darstellbarkeit von Zahlen durch quadratische Formen im Körper der rationalen Zahlen*, J. Reine Angew. Math. 152 (1923), 129–148, and *Über die Äquivalenz quadratischer Formen im Körper der rationalen Zahlen*, J. Reine Angew. Math. 152 (1923), 205–224.
- H. Hasse, *Darstellbarkeit von Zahlen durch quadratische Formen in einem beliebigen algebraischen Zahlkörper*, J. Reine Angew. Math. 153 (1924), 113–130, and *Äquivalenz quadratischer Formen in einem beliebigen algebraischen Zahlkörper*, J. Reine Angew. Math. 153 (1924), 158–162.
- O. T. O'Meara, *Hilbert's eleventh problem: The arithmetic theory of quadratic forms*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 379–400.
- A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry*, MIT, Fall 2013, Lecture 11, Sections 11.1–11.3, and J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer, 1973, Chapter IV, for the proof over $\mathbb{Q}$, as cited on the statement pages.
