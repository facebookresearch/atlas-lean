# Generalized polynomials on the integers

A *generalized polynomial* on $\mathbb Z$ is a function $\mathbb Z\to\mathbb R$ obtained by starting with real polynomials evaluated at integers and applying finitely many of the following operations: pointwise addition, pointwise multiplication and taking the integer part. The last operation sends $f$ to $n\mapsto\lfloor f(n)\rfloor$, where $\lfloor x\rfloor$ is the greatest integer at most $x$.

## Remarks

The source's claims beyond the statement above.

Konieczny asks about the integer-valued members of this class. Conjecture 1.1 says that for every such $g$ with

$$
\liminf_{n\to\infty}\frac{|g(n)|}{n^2}>0,
$$

the first-order theory of $(\mathbb Z;<,+,g)$ is undecidable. [Theorem A](presburger-arithmetic-with-a-generalized-polynomial.md) treats one particular family, not the full conjecture.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None.

## Sources

- Jakub Konieczny, [*Decidability of extensions of Presburger arithmetic by generalised polynomials*](https://arxiv.org/abs/2402.09647v4), Logical Methods in Computer Science 21(4), paper 1 (2025), §1.2, p. 1:2, opening paragraph and Conjecture 1.1, (1.2).
