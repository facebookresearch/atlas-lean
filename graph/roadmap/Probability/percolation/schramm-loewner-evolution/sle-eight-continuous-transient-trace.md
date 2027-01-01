# Existence and transience of the chordal SLE trace at eight

Let $\mathbb H$ be the open upper half-plane. Let $g_t:H_t\to\mathbb H$ be the chordal $\mathrm{SLE}_8$ maps from $0$ to $\infty$, driven by $W_t=\sqrt{8}B_t$ with coefficient $2$ in the Loewner equation, where $B$ is standard real Brownian motion started at zero. Here $H_t$ is the surviving domain at time $t$, and $f_t=g_t^{-1}$.

On one event of probability one, for every $t\ge 0$ the unrestricted limit

$$
\gamma(t)=\lim_{\substack{z\to 0\\z\in\mathbb H}} f_t(W_t+z)
$$

exists in $\overline{\mathbb H}$. The map $\gamma:[0,\infty)\to\overline{\mathbb H}$ is continuous, $\gamma(0)=0$, and $|\gamma(t)|\to\infty$ as $t\to\infty$. For every $t\ge 0$, $H_t$ is the unbounded connected component of $\mathbb H\setminus\gamma([0,t])$.

## Depends on

- [Chordal Schramm–Loewner evolution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-chordal-sle.md)
- [Ordinary chordal SLE trace](../../stochastic-calculus/capacity-two-chordal-loewner-trace-and-hausdorff/is-ordinary-chordal-sle.md)

## Proof depends on

- Convergence of the capacity-parametrized uniform spanning tree Peano-curve driving functions to Brownian motion run at speed eight, and tightness of the mapped Peano curves for locally uniform convergence (Lawler–Schramm–Werner, Theorem 4.4 and Proposition 4.5). The discrete approximation uses a domain bounded by a simple $C^1$ curve, with the tree wired along a proper boundary arc and the Peano curve joining its endpoints.
- Identification of the surviving domains from a joint curve-and-driver limit (the chordal version of Lawler–Schramm–Werner, Lemma 3.14), and continuous extension of the inverse uniformizing maps for the resulting curve-generated domains.
- [A continuous chordal SLE trace is transient](sle-trace-transience.md)

## Proof outline

Map the discrete Peano curves to the half-plane with their start at zero and endpoint at infinity, and parametrize by capacity in the coefficient-$2$ convention. Tightness and driving-function convergence give a subsequential joint limit consisting of a continuous curve and a driver of law $\sqrt{8}B$. The joint limit identifies the driver's surviving domain at each time with the unbounded component left by the limiting curve. The curve-generated domains give continuous inverse boundary values; applying the Loewner maps to short future segments identifies the limiting curve's tip with the inverse boundary value at the driver. Thus the limit is the trace of the $\mathrm{SLE}_8$ chain, not only a limiting family of hulls. At time zero the identity map gives the asserted tip. Transience now applies to this continuous generating trace.

## Sources

- G. F. Lawler, O. Schramm, and W. Werner, *Conformal invariance of planar loop-erased random walks and uniform spanning trees*, Ann. Probab. 32 (2004), 939–995, [published article](https://doi.org/10.1214/aop/1079021469), abstract (p. 939), Theorem 4.4 and Proposition 4.5 (§4.3), and Theorem 4.7 and its proof (§4.4).
- S. Rohde and O. Schramm, *Basic properties of SLE*, Ann. of Math. 161 (2005), 883–924, [published text](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n2-p07.pdf), update on p. 886, update following Theorem 5.1 (p. 899), and §7 update (p. 911).
