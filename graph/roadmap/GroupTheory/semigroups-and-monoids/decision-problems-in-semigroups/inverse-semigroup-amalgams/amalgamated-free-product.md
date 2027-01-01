# Amalgamated free products of presented inverse semigroups

An inverse semigroup amalgam consists of three inverse semigroups $S_1,S_2,U$ and two injective homomorphisms $\omega_i:U\to S_i$ for $i=1,2$. Here every element $x$ has a unique inverse $y$ satisfying $xyx=x$ and $yxy=y$; an identity is not required.

Write $\widetilde X=X\sqcup X^{-1}$ for an alphabet with formal inverses. Suppose that $X_1$ and $X_2$ are disjoint and that $S_i=\mathrm{Inv}\langle X_i\mid R_i\rangle$, with quotient map $\pi_i:\widetilde X_i^+\to S_i$ on nonempty signed words. Choose representatives $\lambda_i:S_i\to\widetilde X_i^+$ with $\pi_i\lambda_i=\mathrm{id}_{S_i}$. In the category of inverse semigroups the amalgamated free product has presentation

$$
S_1 *_U S_2=\mathrm{Inv}\langle X_1\cup X_2\mid R_1\cup R_2\cup R_U\rangle,
$$

where the additional relations identify the two images of each element of $U$:

$$
R_U=\{(\lambda_1(\omega_1(u)),\lambda_2(\omega_2(u))):u\in U\}.
$$

All the relation pairs are read over the combined alphabet. No finiteness condition is imposed on $R_U$.

## Depends on

- [Mutual inverses](../mutual-inverse.md)
- [Nonempty signed words](../nonempty-word.md)
- [The inverse semigroup of a presentation](../semigroup-of.md)
- [The quotient map of a semigroup presentation](../mk.md)

## Proof depends on

None.

## Sources

- E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter machines*, Journal of Pure and Applied Algebra 217 (2013), read as [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), §1, p. 1, and §2, pp. 3–5, especially the presentation preceding §3.
