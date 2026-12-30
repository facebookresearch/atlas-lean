# Undecidability with the twice-rounded product and 1 instead of order

**Corollary 1.2 (Konieczny).** Fix real numbers $\alpha,\beta$ with $\beta\ne 0$ and $1,\alpha,\alpha^2$ linearly independent over $\mathbb Q$. For the [twice-rounded product](twice-rounded-product.md)

$$
g(n)=\bigl\lfloor\beta n\lfloor\alpha n\rceil\bigr\rceil\qquad(n\in\mathbb Z),
$$

the first-order theory of $(\mathbb Z;+,1,g)$ is undecidable. No algorithm decides the truth of every sentence over the integers with addition, the constant $1$ and the unary function $g$. There is no order symbol in this language.

## Remarks

The source's claims beyond the statement above.

Konieczny discusses recovery of order by testing positivity up to finitely many exceptions with a [bounded sum of values of $g$ and a remainder](bounded-sum-test.md) (§1.2, p. 1:3). The sentence about definability of $>$ there names $(\mathbb Z;<,+,g)$, which already includes order. It is Corollary 1.2 that states the undecidability result in the language with $1$ in place of $<$.

## Depends on

- [The twice-rounded product ⌊βn⌊αn⌉⌉](twice-rounded-product.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Deciding membership in a set of sentences](../decides-sentence-set.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Presburger arithmetic with the generalized polynomial ⌊βn⌊αn⌉⌉ is undecidable](presburger-arithmetic-with-a-generalized-polynomial.md)
- [The bounded-sum predicate in the argument for order](bounded-sum-test.md)

## Sources

- Jakub Konieczny, [*Decidability of extensions of Presburger arithmetic by generalised polynomials*](https://arxiv.org/abs/2402.09647v4), Logical Methods in Computer Science 21(4), paper 1 (2025), §1.2, pp. 1:2–1:3, Theorem A, (1.3), Corollary 1.2 and the paragraph immediately preceding it.
