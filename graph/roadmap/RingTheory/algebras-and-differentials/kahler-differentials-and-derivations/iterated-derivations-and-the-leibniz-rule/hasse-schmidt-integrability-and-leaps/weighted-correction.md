# A weighted correction isolates a higher component modulo an ideal

Let $k$ have prime characteristic $p$, $A$ be a commutative $k$-algebra and $I\subseteq A$ an ideal. Let $n>1$ be divisible by $p$ but not a power of $p$, put $q=p^t$ for the largest power of $p$ dividing $n$, and $N=(n+1)q$. Suppose an infinite Hasse–Schmidt sequence $D$ preserves $I$ through degree $n-1$. There is a length-$N$ sequence $G$ whose degrees $1$ through $2q$ vanish and whose components through $N-1$ preserve $I$, with

$$\left(G_N-\binom{n}{q}D_n\right)(I)\subseteq I.$$

The binomial coefficient acts through $k$.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Semirings and formal power series on a free monoid](../../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md), on one letter for the coefficientwise Cauchy product.

## Expansion

The bivariate construction substitutes the sum of the two parameters into $D$ and composes with the inverse external product of $D$ with itself. Substitute powers $q+1$ and $q$ of one parameter and truncate. Lemmas 1.47–1.50 supply the axis vanishings and the binomial-coefficient test; the bivariate parameter substitution still needs to be formalized.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §§1.3–1.4, Notations 1.37, 1.43, 1.46, 1.51 and Lemma 1.52, pp. 9–12, specialized to the nonpower multiples used in §4. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
