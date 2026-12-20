# Zero divisors in formal power series rings

Let $R$ be a unital semiring, not necessarily commutative, and $I$ any set. Write $A=R[[X_i:i\in I]]$ for formal series in commuting central indeterminates, with a coefficient for each finitely supported exponent vector $I\to\mathbb N$. Assume that $ab=0$ in $R$ implies $a=0$ or $b=0$. The corresponding implication holds for series: for $F,G\in A$,

$$FG=0\quad\Longrightarrow\quad F=0\ \text{or}\ G=0.$$

No separate $1_R\ne0_R$ assumption is needed. This is a statement about zero products, not an assertion of cancellation for equal nonzero products in arbitrary semirings.

## Idea

Well-order the variables and use the associated lexicographic monomial order. For nonzero series $F,G$ with least supported exponents $a,b$, every coefficient of $FG$ below $a+b$ vanishes, and the coefficient at $a+b$ is $F_aG_b$. Over a semiring without zero divisors this coefficient is nonzero. For a general semiring the one-sided constant-term tests instead require that the constant coefficient be a non-zero-divisor on the relevant side; a nonzero coefficient alone does not suffice. The monomial test likewise depends on regularity of its coefficient.

Related reading: [Units of the power series ring](../../units-order-and-completion/unit-criterion.md), [Order of a product of formal power series](../../units-order-and-completion/order-of-a-product.md), [Power series over a domain form a domain](../../units-order-and-completion/power-series-over-a-domain.md).

## Statements

- [Formal series inherit the absence of zero divisors](absence-of-zero-divisors.md)
- [Detecting zero products with the series on the left](constant-term-on-the-left.md) — detects left regularity from the constant coefficient.
- [Detecting zero products with the series on the right](constant-term-on-the-right.md) — gives the corresponding right-sided test.
- [When a monomial is a two-sided non-zero-divisor](regular-monomials.md) — specializes regularity to a single monomial.
- [Multiplication by an indeterminate detects zero on either side](each-variable-is-regular.md) — applies the monomial test to the indeterminates.
- [The weighted order of a product is the sum of the weighted orders](weighted-order-of-a-product.md) — relates nonzero initial terms to the order of a product.
- [Weighted order is additive over a finite product of series](weighted-order-of-a-finite-product.md) — iterates the product calculation over finitely many factors.

## Sources

- B. Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), Lemma 2.2 and its proof, p. 4, for the one-variable domain and least-exponent calculation; Definition 8.1(i) and the subsequent discussion, p. 42, for finitely many variables over a field; Appendix, p. 59, for the domain case.
