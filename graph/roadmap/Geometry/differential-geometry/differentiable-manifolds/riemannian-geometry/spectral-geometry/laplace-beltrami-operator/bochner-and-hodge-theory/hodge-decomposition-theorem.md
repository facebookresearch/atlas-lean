# Hodge decomposition theorem

On a closed oriented Riemannian manifold $(M, g)$, the space of smooth $k$-forms decomposes as the $L^2$-orthogonal direct sum of harmonic, exact, and coexact $k$-forms.

Let $(M, g)$ be a compact, oriented smooth $n$-dimensional Riemannian manifold without boundary, and fix $0 \le k \le n$. Let $H : \Omega^k(M) \to \mathcal{H}^k(M)$ be the $L^2$-orthogonal projection onto harmonic $k$-forms, and let $G : \Omega^k(M) \to \mathcal{H}^k(M)^\perp$ be the Green operator inverting $\Delta_H$ on $\mathcal{H}^k(M)^\perp$ (with $G|_{\mathcal{H}^k} = 0$).

Then for every $\omega \in \Omega^k(M)$,

$$\omega = H(\omega) + \Delta_H G(\omega) = H(\omega) + d(d^* G \omega) + d^*(d G \omega),$$

yielding an $L^2$-orthogonal direct sum decomposition

$$\Omega^k(M) = \mathcal{H}^k(M) \oplus d\Omega^{k-1}(M) \oplus d^*\Omega^{k+1}(M),$$

where $\Omega^{-1}(M) = \Omega^{n+1}(M) = 0$. Moreover, $G$ commutes with $d$, $d^*$, $\star$, and $\Delta_H$.

## Depends on

- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)
- [Harmonic differential forms](harmonic-forms.md)

## Proof depends on

- [Harmonic forms are exactly the closed and coclosed forms](closed-and-coclosed-forms.md)
- [Finite dimension of the space of harmonic forms](finite-dimensional-harmonic-space.md)
- [Solvability of the Hodge equation on smooth forms](solvability-of-the-hodge-laplacian.md)

## Sources

- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6, §6.2, Theorem 6.8, pp. 222–224.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley, 1978, Ch. 0, §6, pp. 82–84.
