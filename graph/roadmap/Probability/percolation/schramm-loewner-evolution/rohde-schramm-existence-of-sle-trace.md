# Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace

Let $\mathbb H=\{z\in\mathbb C:\operatorname{Im}z>0\}$ and fix $\kappa\ge 0$. Let $B$ be standard real Brownian motion started at zero. Let $g_t:H_t\to\mathbb H$ be the chordal Loewner maps driven by $W_t=\sqrt{\kappa}B_t$, with normalization $\partial_t g_t(z)=2/(g_t(z)-W_t)$ and $g_0(z)=z$. Here $H_t$ is the domain of points that survive through time $t$, and $f_t=g_t^{-1}$.

On one event of probability one, for every $t\ge 0$ the unrestricted limit

$$
\gamma(t)=\lim_{\substack{z\to 0\\z\in\mathbb H}} f_t(W_t+z)
$$

exists in $\overline{\mathbb H}$. The resulting map $\gamma:[0,\infty)\to\overline{\mathbb H}$ is continuous, starts at $0$, and satisfies $\lim_{t\to\infty}|\gamma(t)|=\infty$. For every $t\ge 0$, $H_t$ is the unbounded connected component of $\mathbb H\setminus\gamma([0,t])$. In particular, the vertical limit $\lim_{y\downarrow 0}f_t(W_t+iy)$ gives the same trace tip.

## Depends on

- [Chordal Schramm–Loewner evolution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-chordal-sle.md)
- [Ordinary chordal SLE trace](../../stochastic-calculus/capacity-two-chordal-loewner-trace-and-hausdorff/is-ordinary-chordal-sle.md)

## Proof depends on

- [Joint continuity of the inverse map at the SLE tip away from eight](sle-joint-tip-boundary-extension.md)
- [Continuous radial limits generate chordal Loewner hulls](loewner-radial-limits-generate-hulls.md)
- [A continuous chordal SLE trace is transient](sle-trace-transience.md)
- [Existence and transience of the chordal SLE trace at eight](sle-eight-continuous-transient-trace.md)

## Proof outline

For $\kappa\ne 8$, joint continuity supplies the continuous vertical limits simultaneously in time. The deterministic radial-limit criterion gives hull generation and extends each inverse map to the real boundary, so the unrestricted tip limits agree with the vertical ones. Apply transience to the resulting trace. At $\kappa=8$, use the uniform spanning tree Peano-curve argument for continuous generation and boundary extension, followed by transience. The initial value follows from $f_0(z)=z$ and $W_0=0$.

## Sources

- S. Rohde and O. Schramm, *Basic properties of SLE*, Ann. of Math. 161 (2005), 883–924, [published text](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n2-p07.pdf), Theorem 5.1 and its update (p. 899), Theorem 7.1 and the update in §7 (pp. 909, 911), and the update on p. 886.
- G. F. Lawler, O. Schramm, and W. Werner, *Conformal invariance of planar loop-erased random walks and uniform spanning trees*, Ann. Probab. 32 (2004), 939–995, [published article](https://doi.org/10.1214/aop/1079021469), abstract (p. 939) and Theorem 4.7 (§4.4).
