# Reciprocal sum of the amicable numbers in $\mathcal A_0$

Let $\mathcal A_0$ be the set of amicable numbers of
[the Nguyen–Pomerance subfamilies](nguyen-pomerance-subfamilies.md): those $n < 10^{14}$, those in a
pair of opposite parity, and those with $10^{14} < n < e^{300}$ and $4 \nmid \sigma(n)$. Then

$$
\sum_{n \in \mathcal A_0} \frac{1}{n} < 2.826.
$$

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](nguyen-pomerance-subfamilies.md)

## Proof depends on

- [Reciprocal sum of the amicable numbers below $10^{14}$](amicable-reciprocal-sum-below-ten-to-the-fourteen.md)

The other estimates and computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance bound the three parts of $\mathcal A_0$
separately, with case work and computation:

- the amicable numbers below $10^{14}$ contribute less than $0.012$ (the linked computation);
- a member $n$ of a pair of opposite parity has $\sigma(n)$ odd, so $n$ is a square or twice a square,
  none of them below $10^{14}$, and their display (3.1) bounds the remaining squares and doubled
  squares by $2/10^7$;
- an even $n$ with $2 \,\|\, \sigma(n)$ is $pm$ with $p \equiv 1 \pmod 4$ prime and $m$ a square or
  twice one; for $p > 10^{14}$ their Lemma 2.6 (the Rosser–Schoenfeld estimate for $\sum_{p \le x} 1/p$,
  their reference [18], Theorem 5) gives less than $2.753$, and for $p < 10^{14}$ they use
  $\pi(t) < \mathrm{Li}(t)$ for $t < 10^{19}$ (Büthe, their reference [5]), the computed bound
  $\sum_{p < 10^{14}} p^{-1/2} < 332\,460$ and the value $\pi(10^{14}) = 3\,204\,941\,750\,802$.

A good expansion states these steps, with the cited estimates and the two numerical facts as inputs
of their own.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 3.1
  and its proof, p. 1509, with Lemma 2.6, p. 1506. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
