# The formal binomial family of a Hahn series

Let $G$ be a linearly ordered additive commutative monoid in which translation preserves and reflects order. Let $R$ be a commutative binomial ring with identity, $A$ a commutative $R$-algebra, $x$ a Hahn series on $G$ with coefficients in $A$, and $s\in R$. Here $\binom{s}{n}$ is the binomial coefficient in $R$, acting on series through the $R$-algebra structure of $A$.

The **binomial family** of $x$ with exponent $s$ is a formally summable family indexed by $n\geq 0$. When $x-1$ has positive order, its $n$th term is

$$B_n=\binom{s}{n}\,(x-1)^n.$$

Order means the least exponent of a nonzero coefficient, with order $+\infty$ for zero. Formal summability means the union of the supports is well-ordered and only finitely many terms contribute at each exponent. When $x-1$ does not have positive order the defined family is instead $B_0=1$ and $B_n=0$ for $n>0$; this convention is not an assertion that the displayed binomial expansion works there.

## Related results

- [The binomial coefficient operation on a binomial structure](https://github.com/facebookresearch/atlas-lean/blob/671d2a87932e902d49d399a99905116451732395/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/binomial-rings-and-integer-valued-polynomials/binomial-coefficient-operation.md)
- [The terms of a power series at a positive-order Hahn series](https://github.com/facebookresearch/atlas-lean/blob/c6c82ff44fa1846d46700535d4af8f20bbbf8ea3/graph/roadmap/RingTheory/formal-power-series/hahn-series/power-series-evaluation-in-hahn-series/terms-at-positive-order.md)

## Sources

- G. A. Edgar, [*Transseries for Beginners*](https://people.math.osu.edu/edgar.2/preprints/trans_begin/beginners.pdf), author’s preprint, Definition 3.87, p. 30, for the binomial series of a small perturbation of one in defining real powers of transseries; not for the full algebra-valued construction or its fallback convention.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.binomialFamily](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Binomial.lean#L41 "HahnSeries.SummableFamily.binomialFamily").
