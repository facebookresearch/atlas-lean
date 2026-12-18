# Diagonal and off-diagonal contractions of the 2D Burgers and AKPZ creation operators

For a diagonal operator inserted between a creation operator and its adjoint, the resulting quadratic form splits exactly into one diagonal contraction and two off-diagonal contraction classes, according to whether the two created momentum pairs share two, one, or no Fourier variables.

Let $Z$ be a positive operator on symmetric Fock space that is diagonal in the chaos decomposition and in Fourier variables, with multiplier $\zeta_n$. For $\varphi$ in the $n$th homogeneous chaos, expand

$$
\langle \mathcal{A}_+^* Z\mathcal{A}_+\varphi,\varphi\rangle.
$$

The summands in which the two copies of $\mathcal{A}_+$ choose the same unordered pair form the diagonal term. The summands in which their pairs share exactly one Fourier variable form the first off-diagonal term, and those in which the pairs are disjoint form the second off-diagonal term. These three classes exhaust the expansion.

For the regularized 2D AKPZ operator, the two off-diagonal coefficients depend only on $n$ and have orders $O(n^2)$ and $O(n^3)$, respectively. For the regularized 2D stochastic Burgers operator, the corresponding coefficients are proportional to $n(n-1)$ and $n(n-1)(n-2)$, with the directional factors $(\mathfrak{w}\cdot(k_1+k_2))(\mathfrak{w}\cdot(k_1+k_3))$ and $(\mathfrak{w}\cdot(k_1+k_2))(\mathfrak{w}\cdot(k_3+k_4))$ in the two classes.

## Depends on

- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Proof depends on

- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Lemma 3.6 and (3.20)–(3.24), [Wiley](https://doi.org/10.1002/cpa.22108).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), Lemma 3.4.7 and (3.28)–(3.29), [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
