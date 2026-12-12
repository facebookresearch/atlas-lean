# Convergence of the renormalized periodic Cole–Hopf cutoffs

Fix the [periodic KPZ normalization](periodic-kpz-fourier-cutoff.md), including $\lambda>0$, and fix $h_0\in C^\beta(\mathbb S^1)$ with $0<\beta<1/2$, using the closure of smooth functions in the Hölder norm. Use the Fourier-multiplied noises $\xi_\varepsilon$. Let $Z_\varepsilon$ be the positive Itô mild solution of the periodic multiplicative stochastic heat equation with the cut-off noise and initial data $e^{\lambda h_0}$. Write $h_\varepsilon=\lambda^{-1}\log Z_\varepsilon$.

The cut-off height has the renormalized equation

$$
\partial_t h_\varepsilon=\partial_x^2h_\varepsilon+\lambda(\partial_xh_\varepsilon)^2
-\lambda\sum_{k\in\mathbb Z}\varphi(\varepsilon k)^2+\xi_\varepsilon,
\qquad h_\varepsilon(0)=h_0.
$$

For every $T>0$, $h_\varepsilon$ converges in probability in $C([0,T],C^\beta)$ to the periodic Cole–Hopf solution driven by the original noise on the same probability space. The displayed subtraction is the exact discrete Itô constant for the cut-off noise.

## Depends on

- [Hairer’s periodic KPZ normalization and Fourier cutoff](periodic-kpz-fourier-cutoff.md)

## Proof depends on

- [Itô’s formula for Itô processes with locally integrable coefficients](../../../stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md) (applied locally to the positive finite-cutoff solution at a fixed spatial point)

## Expansion

Record periodic positive Itô mild solvability for initial data $e^{\lambda h_0}$, continuity of those solutions in the spatial Fourier cutoff, and the Itô correction (5). Keep the trace at $t=0$ in $C^\beta$ in this comparison. A real-line stochastic heat equation with measure initial data does not supply the required periodic estimate.

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, [journal version](https://doi.org/10.4007/annals.2013.178.2.4), (3)–(5) and their discussion, p. 562, and the last paragraph of the proof of Theorem 1.1, p. 582, for convergence in probability in $C([0,T],C^\beta)$.
