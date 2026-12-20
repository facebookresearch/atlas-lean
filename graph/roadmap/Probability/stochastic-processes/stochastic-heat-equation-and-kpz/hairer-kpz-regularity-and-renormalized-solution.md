# Rough-path solution map for the 1D KPZ equation

Use [Hairer’s periodic KPZ convention](hairer-rough-kpz/periodic-kpz-fourier-cutoff.md): the circle has length $2\pi$, the Laplacian is $\partial_x^2$, the coupling is $\lambda>0$, and the real space-time white noise has covariance $4\pi\delta(x-y)\delta(t-s)$. Let $\mathcal X$ be [Hairer’s Polish space of enhanced data](hairer-rough-kpz/kpz-enhanced-data-space.md), with measurable lift $\Psi:\Omega\to\mathcal X$. Use $C^\alpha$ for the closure of smooth functions in the spatial Hölder norm and, for $\alpha>0$, $\overline C^\alpha=C^\alpha\cup\{\infty\}$ with neighborhoods of $\infty$ given by the complements of bounded norm balls, together with $\infty$.

For every $0<\beta<1/2$ there are a lower semicontinuous maximal lifetime $T_\star:C^\beta\times\mathcal X\to(0,\infty]$ and an extended solution map $\mathcal S_{\rm R}$, with paths continuous at positive times in $\overline C^{1/2-\beta}$. If the lifetime is finite, the $C^{1/2-\beta}$ norm diverges as time approaches it from below, and the extended path is $\infty$ at and after the lifetime. The evaluation

$$
(t,h_0,\psi)\longmapsto\mathcal S_{\rm R}(h_0,\psi)(t)
$$

is continuous for $0<t<T_\star(h_0,\psi)$. The positive-time topology does not prescribe the $C^{1/2-\beta}$ norm of the initial datum at time zero. For each fixed $h_0\in C^\beta$, almost surely $T_\star(h_0,\Psi(\omega))=\infty$ and the resulting path, with initial value $h_0$, agrees with the periodic Cole–Hopf solution $\mathcal S_{\rm CH}(h_0,\omega)$. The exceptional null set may depend on $h_0$.

## Depends on

- [Hairer’s periodic KPZ normalization and Fourier cutoff](hairer-rough-kpz/periodic-kpz-fourier-cutoff.md)
- [Hairer’s KPZ enhanced data space](hairer-rough-kpz/kpz-enhanced-data-space.md)

## Proof depends on

- [Hairer’s local fixed point for the periodic KPZ remainder](hairer-rough-kpz/kpz-controlled-remainder-fixed-point.md)
- [Convergence of Hairer’s renormalized KPZ tree fields](hairer-rough-kpz/kpz-renormalized-tree-convergence.md)
- [Convergence of the KPZ spatial rough components](hairer-rough-kpz/kpz-spatial-rough-components.md)
- [Convergence of the renormalized periodic Cole–Hopf cutoffs](hairer-rough-kpz/periodic-cole-hopf-cutoff-convergence.md)

## Expansion

Record the compatibility of the smooth controlled update with the renormalized equation, the comparison of the discrete Itô subtraction (5) with the tree convention (18)–(19), and the finite-horizon argument that rules out explosion for each fixed initial datum. Use the deterministic continuation estimate in Proposition 1.2 and the two approximation limits in the proof of Theorem 1.1.

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, [journal version](https://doi.org/10.4007/annals.2013.178.2.4), Theorem 1.1 and the definition of $\overline C^\alpha$, pp. 563–564; Proposition 1.2 and Remark 1.5, pp. 565–566, and the proofs, pp. 581–582. The evaluation-continuity claim is for strictly positive times.
