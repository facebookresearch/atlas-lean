# A degree bound on interlaced membership tests

Let $S\subseteq\mathbb R$ be semialgebraic. Fix a description of membership by the signs of finitely many real polynomials in one variable and let $D$ be the sum of the degrees of its nonzero polynomials. If

$$
s_1>r_1>s_2>r_2>\cdots>s_n>r_n,
\qquad s_i\in S,\quad r_i\notin S\quad(1\le i\le n),
$$

then $n\le D$. In particular no infinite pair of strictly interlaced sequences can satisfy these membership tests for every index. No limit of the sequences is assumed.

## Depends on

- [Semialgebraic set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic.md)
- [Polynomials in one variable](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)

## Proof depends on

- [Sign-condition normal form](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/exists-eq-set-of-sign-eval.md)
- [Root cuts for a polynomial sign test](root-cuts-for-a-polynomial-sign-test.md)
- [Natural cardinality under an injection](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/natural-cardinality-under-an-injection.md)

## Expansion

Use closed intervals $[r_i,s_i]$ to allow a sign test to vanish at either endpoint. Pick a cut in each and prove that different intervals cannot use the same cut.

## Sources

Derived here. The application is to [stable planar matrix pairs](stable-planar-matrix-pairs-are-not-semialgebraic.md).
