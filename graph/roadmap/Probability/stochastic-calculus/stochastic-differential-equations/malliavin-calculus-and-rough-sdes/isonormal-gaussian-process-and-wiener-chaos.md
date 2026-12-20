# Isonormal Gaussian process and Wiener chaoses

An isonormal Gaussian process $W = \{W(h) : h \in H\}$ over a separable real Hilbert space $H$ is a centered Gaussian family with covariance $\mathbb{E}[W(h)W(g)] = \langle h, g \rangle_H$; its Wiener chaoses $\mathcal{H}_n$ are pairwise orthogonal subspaces of $L^2(\Omega, \mathcal{F}^W)$.

Let $H$ be a separable real Hilbert space with inner product $\langle \cdot, \cdot \rangle_H$. An **isonormal Gaussian process** indexed by $H$ on a complete probability space $(\Omega, \mathcal{F}, \mathbb{P})$ is a linear map $W : H \to L^2(\Omega, \mathcal{F}, \mathbb{P})$ such that for every $h \in H$, $W(h)$ is centered Gaussian with variance $\|h\|_H^2$, so $\mathbb{E}[W(h) W(g)] = \langle h, g \rangle_H$ for all $h, g \in H$. Let $\mathcal{F}^W = \sigma(W(h) : h \in H)$ (completed). For each integer $n \ge 0$, the **$n$-th Wiener chaos** $\mathcal{H}_n$ is the closed linear subspace of $L^2(\Omega, \mathcal{F}^W, \mathbb{P})$ spanned by $\{\mathrm{He}_n(W(h)) : h \in H,\; \|h\|_H = 1\}$, where $\mathrm{He}_n(x) = (-1)^n e^{x^2/2} \frac{d^n}{dx^n} e^{-x^2/2}$ is the $n$-th probabilists' Hermite polynomial (Nualart divides by $n!$, spanning the same subspace). They are pairwise orthogonal, and $L^2(\Omega,\mathcal F^W,\mathbb P)$ is their orthogonal sum ([Wiener–Itô chaos decomposition](../../../stochastic-processes/singular-spdes/mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md)).

On classical one-dimensional Wiener space $H = L^2([0, T])$, $W(h) = \int_0^T h(t)\, dB_t$ and $\mathcal{H}_n$ consists of $n$-fold iterated Itô integrals of symmetric kernels in $L^2([0, T]^n)$.

## Depends on

- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](../../../stochastic-processes/singular-spdes/mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md)
- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Itô integral as an element of $L^2$](../../it-integral/ito-integral-l2.md)

## Proof depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Itô integral as an element of $L^2$](../../it-integral/ito-integral-l2.md)

## Sources

- D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Probability and Its Applications, Springer (2006), [Springer](https://link.springer.com/book/10.1007/3-540-28329-3), Chapter 1, Section 1.1, Definition 1.1.1 and Theorem 1.1.1.
- D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of Kansas, <http://web.archive.org/web/20250909115259/https://nualart.ku.edu/Course.pdf>, Section 3.4 (isonormal processes) and Theorem 6.2 (Brownian chaos decomposition).
