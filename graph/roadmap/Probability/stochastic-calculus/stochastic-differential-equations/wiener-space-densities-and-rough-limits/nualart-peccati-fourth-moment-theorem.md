# Nualart-Peccati fourth moment theorem

For normalized multiple Wiener integrals of fixed order, convergence of the fourth moment to three is equivalent to convergence in law to the standard Gaussian.

**Theorem (Nualart–Peccati fourth moment theorem).** Let $W$ be an isonormal Gaussian process on a real separable Hilbert space $H$, fix an integer $q\ge2$, and let $F_n=I_q(f_n)$ with $f_n\in H^{\odot q}$ be multiple Wiener integrals such that $\mathbb E[F_n^2]=q!\,\|f_n\|^2_{H^{\otimes q}}\to1$. Then the following are equivalent:

1. $F_n$ converges in distribution to a standard Gaussian random variable;
2. $\mathbb E[F_n^4]\to3$;
3. $\|f_n\otimes_rf_n\|_{H^{\otimes(2q-2r)}}\to0$ for every $r=1,\dots,q-1$, where $\otimes_r$ is the contraction of order $r$.

## Expansion

Express the fourth cumulant of a multiple integral through the product formula as a positive combination of squared norms of contractions, which gives the equivalence of 2 and 3. Show 1 implies 2 by hypercontractivity, which gives uniform integrability of fourth powers on a fixed chaos. Prove 3 implies 1 by computing the characteristic function through the Malliavin integration-by-parts identity and showing that the norm of DF_n concentrates.

## Depends on

- [Isonormal Gaussian process and Wiener chaoses](../malliavin-calculus-and-rough-sdes/isonormal-gaussian-process-and-wiener-chaos.md)

## Proof depends on

- [Isonormal Gaussian process and Wiener chaoses](../malliavin-calculus-and-rough-sdes/isonormal-gaussian-process-and-wiener-chaos.md)
- [Skorokhod divergence operator and Malliavin integration by parts](../malliavin-calculus-and-rough-sdes/skorokhod-divergence-and-malliavin-integration-by-parts.md)
- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](../malliavin-calculus-and-rough-sdes/malliavin-derivative-and-sobolev-spaces.md)

## Sources

- D. Nualart and G. Peccati, Central limit theorems for sequences of multiple stochastic integrals, Annals of Probability 33 (2005), 177-193, Theorem 1, <https://doi.org/10.1214/009117904000000621>.
