# Vandermonde’s identity for commuting binomial arguments

Let $R$ be an associative ring with identity equipped with a binomial structure. If $r,s\in R$ satisfy $rs=sr$, then for every integer $k\geq0$,

$$
\binom{r+s}{k}=\sum_{i+j=k}\binom{r}{i}\binom{s}{j},
$$

where the sum ranges over nonnegative $i,j$. No commutativity assumption is made on other pairs of ring elements.

## Sources

- Q. R. Xantcha, [*Binomial Rings: Axiomatisation, Transfer and Classification*](https://arxiv.org/pdf/1104.1931v4), arXiv:1104.1931v4, Theorem 2(i), p. 3, for commutative unital binomial rings.
- G. Horel, [*Binomial rings and homotopy theory*](https://arxiv.org/pdf/2211.02349v1), arXiv:2211.02349v1, proof of Proposition 2.1, p. 4, for the identity in two polynomial variables. The declaration permits arbitrary rings with a binomial structure when the two arguments commute.
- Mathlib: [Ring.add_choose_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Binomial.lean#L524 "Ring.add_choose_eq").
