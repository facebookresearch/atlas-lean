# Positive parity moments from a boundary bound

Let $E_1,\ldots,E_m$ be triples of distinct variables among $n\ge3$ variables, and assign each triple a sign $b_j\in\{-1,1\}$. Suppose that for some integer $L\ge48$, every nonempty set of at most $L$ indices has at least half as many variables appearing exactly once in those triples as there are selected indices.

For Boolean variables $x_i\in\{0,1\}$ put $z_i=2x_i-1$. There exists a degree-$d$ pseudo-expectation, where $d=2\lfloor L/16\rfloor$, satisfying all equations

$$
\prod_{i\in E_j}z_i=b_j\qquad(1\le j\le m).
$$

In particular the expectation of the difference of the two sides times any polynomial of degree at most $d-3$ is zero, and the expectation of every square of a polynomial of degree at most $d/2$ is nonnegative.

## Depends on

- [Degree-$d$ pseudo-expectation](../lasserre-hierarchy/pseudo-expectation.md)

## Expansion

Check the source for the degree convention. For positivity, group monomials by whether their product is witnessed by a small set of equations. Local consistency alone does not establish positivity of the whole moment matrix.

## Sources

- G. Schoenebeck, "Linear level Lasserre lower bounds for certain k-CSPs", FOCS (2008). The formulation and constants are derived in the contributing change.
