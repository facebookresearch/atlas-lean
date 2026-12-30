# Root cuts for a polynomial sign test

Let $p_1,\ldots,p_m\in\mathbb R[X]$. Suppose membership of $x$ in $S\subseteq\mathbb R$ is determined by the signs of $p_1(x),\ldots,p_m(x)$, with zero a separate sign. Put

$$
F=\bigcup_{i:\,p_i\ne0}\{x\in\mathbb R:p_i(x)=0\},\qquad
D=\sum_{i:\,p_i\ne0}\deg p_i.
$$

Then $|F|\le D$. Every interval disjoint from $F$ has constant sign vector and hence constant membership in $S$. In particular membership is locally constant off $F$. If the list is empty or consists entirely of zero polynomials, then $F$ is empty.

## Depends on

- [Polynomials in one variable](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Locally constant functions](../../../../Topology/function-spaces/locally-constant-functions/locally-constant-functions.md)

## Proof depends on

- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Cardinality of a union of two finite sets](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-union-le.md)
- [Continuous evaluation of a polynomial](../../../../Topology/topological-rings-fields/continuity-of-polynomial-evaluation/continuous-evaluation-of-a-polynomial.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Expansion

Treat zero polynomials as constant sign coordinates rather than taking their zero sets. Count distinct roots once even when a root occurs in several polynomials.

## Sources

Derived here. The sign presentation is the [sign-condition normal form](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/exists-eq-set-of-sign-eval.md) in one variable.
