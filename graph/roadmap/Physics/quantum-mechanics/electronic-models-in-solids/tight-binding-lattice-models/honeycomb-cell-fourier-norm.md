# Fourier norm identity on the honeycomb reciprocal torus

**Lemma (Parseval identity for the cell Fourier transform).** Let $a_1,a_2$ be the Bravais generators of the honeycomb cell lattice $\Lambda=\mathbb Z a_1\oplus\mathbb Z a_2$. Let $\Lambda^*=\{G\in\mathbb R^2:G\cdot R\in 2\pi\mathbb Z\text{ for every }R\in\Lambda\}$, and equip $\mathbb R^2/\Lambda^*$ with the measure $\mu$ obtained by normalizing Lebesgue measure on a fundamental reciprocal cell to total mass one. For finitely supported cell amplitudes $\psi:\Lambda\to\mathbb C^2$, with one coordinate for each sublattice, the cell Fourier transform satisfies

$$
\int_{\mathbb R^2/\Lambda^*}\left\|\sum_{R\in\Lambda}e^{-ik\cdot R}\psi(R)\right\|_{\mathbb C^2}^2\,d\mu(k)
=\sum_{R\in\Lambda}\|\psi(R)\|_{\mathbb C^2}^2,
$$

where $k$ denotes a point on the reciprocal torus and $\|\cdot\|_{\mathbb C^2}$ is the Euclidean norm. This is the standard $L^2$ Parseval identity for torus characters, applied to each coordinate and summed. The normalization to total mass one is a convention of this lemma, not the unnormalized cell integral used by Fefferman–Lee-Thorp–Weinstein in Section 2.1.

## Depends on

- [Honeycomb Bravais](honeycomb-bravais.md)

## Sources

- C. L. Fefferman, J. P. Lee-Thorp and M. I. Weinstein, "Honeycomb Schrödinger operators in the strong binding regime", *Communications on Pure and Applied Mathematics* 71, 1178–1270 (2018), [doi.org](https://doi.org/10.1002/cpa.21735); arXiv:1610.04930v2, Section 2.1 for the dual lattice and fundamental dual cell conventions, and Section 1.5, item (8), for the coefficient sum defining the squared Sobolev norm at order zero. These passages supply conventions, not the Parseval identity or the probability normalization used here.
