# Transfer of binomial identities from the integers

Let $S$ be a finite set, possibly empty, and let $u,v$ be [binomial terms](evaluation-of-binomial-terms.md) over $S$. They may use $0,1$, the variables in $S$, sums, products, additive inverses and nested binomial coefficients with fixed nonnegative lower indices. Write $t_A(a)$ for the value of a term $t$ at an assignment $a:S\to A$.

Suppose $u_{\mathbb Z}(a)=v_{\mathbb Z}(a)$ for every $a:S\to\mathbb Z$, including assignments with negative values. Then for every commutative binomial ring $A$ with identity and every $b:S\to A$,

$$
u_A(b)=v_A(b).
$$

Here $A$ is additively torsion-free and $\binom{x}{n}$ is the unique element of $A$ whose $n!$ multiple is $\prod_{i=0}^{n-1}(x-i\cdot 1)$, required to exist for every $x\in A$ and integer $n\geq 0$. The empty product is $1$.

## Depends on

- [Evaluation of binomial terms](evaluation-of-binomial-terms.md)
- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Binomial structure from rising factorials](binomial-structure.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)

## Proof depends on

- [Binomial terms give integer-valued rational polynomials](binomial-term-polynomial-interpretation.md)
- [Integer tuples detect equality of integer-valued polynomials](integer-tuples-detect-polynomial-equality.md)
- [Integer-valued rational polynomials in a set of variables](integer-valued-polynomials-on-integer-tuples.md)
- [Polynomial equality on a product of infinite sets](polynomial-equality-on-infinite-products.md)
- [The free binomial ring on a set is its integer-valued polynomial ring](free-binomial-ring-on-a-set.md)
- [Unital homomorphisms preserve binomial coefficients](homomorphisms-preserve-binomial-operations.md)

## Sources

- Q. Xantcha, [*Polynomiality*](https://www2.math.su.se/reports/2009/2/2009-2.pdf), Stockholm University licentiate thesis, Research Reports in Mathematics 2009:2, Chapter 1, §5, Theorem 4 and the characterization following it, p. 17; §§8–9, Theorems 7 and 8 and their proofs, pp. 18–19. The thesis calls these rings numerical rings.
- G. Horel, [*Binomial rings and homotopy theory*](https://geoffroy.horel.org/binomial.pdf), *J. Reine Angew. Math.* (2024), §1, Definition 1.1, Notation 1.2 and the discussion of the left adjoint through Notation 1.4, pp. 3–4 of the author's copy.
- Q. R. Xantcha, [*Binomial Rings: Axiomatisation, Transfer and Classification*](https://arxiv.org/pdf/1104.1931v4), arXiv:1104.1931v4, §3, pp. 9–10, the term algebra and Theorems 4 and 5.
