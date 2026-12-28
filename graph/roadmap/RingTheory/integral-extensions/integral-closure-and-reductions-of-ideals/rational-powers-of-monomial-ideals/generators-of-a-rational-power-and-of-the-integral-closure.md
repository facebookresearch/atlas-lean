# Each minimal generator of a rational power is close to one of an integral closure

Let $I$ be a monomial ideal in $R=K[x_1,\ldots,x_d]$ over a field, where $d\ge1$, let $p,q$ be positive integers, and let $J=\{y\in R:y^q\in\overline{I^p}\}$, where the bar denotes integral closure. If $x^a$ is a minimal monomial generator of $J$, then there is a minimal monomial generator $x^b$ of $\overline{I^p}$ with

$$
0\le q\,a_i-b_i\le q-1\qquad(1\le i\le d).
$$

In particular $\sum_{i=1}^d(q\,a_i-b_i)\le d(q-1)$.

## Depends on

- [The unique irredundant monomial generating set](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/minimal-generators.md)
- [Integral dependence over an ideal](../integral-over-an-ideal.md)
- [Rational powers from the lattice points of a Newton polyhedron](lattice-points-and-integral-closure.md)

## Expansion

Compare the statement with the cited lemma, which gives the bound on the sum. The proof uses only that $J$ and $\overline{I^p}$ are monomial ideals.

## Sources

- Pratik Dongre, Benjamin Drabkin, Josiah Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu and Tingting Tang, *Computing rational powers of monomial ideals*, *Journal of Symbolic Computation* **116** (2023), 39–57, <https://doi.org/10.1016/j.jsc.2022.08.018>; in the numbering of arXiv:2101.10462v2, (3.1), p. 4, and Lemma 3.4, p. 5 (not read; unverified), for the rational power and the question.
- The statement in this form is derived here.
