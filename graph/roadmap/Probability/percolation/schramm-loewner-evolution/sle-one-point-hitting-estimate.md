# One-point hitting estimate for chordal SLE

Fix $0<\kappa<8$. Let $\gamma$ be chordal $\mathrm{SLE}_\kappa$ from $0$ to $\infty$ in the upper half-plane $\mathbb H$, and set $\Gamma=\gamma([0,\infty))$, $s=1-\kappa/8$. For $z\in\mathbb H$ and $0<\varepsilon<\operatorname{Im}(z)/2$,

$$\mathbb P\big(\Gamma\cap B(z,\varepsilon)\ne\emptyset\big)\asymp_\kappa \left(\frac{\varepsilon}{\operatorname{Im}z}\right)^s(\sin\arg z)^{8/\kappa-1}.$$

Here $B$ is a Euclidean disk, $\arg z\in(0,\pi)$, and the comparison is above and below by positive constants. In particular, uniformly for centers in a fixed compact subset of $\mathbb H$ and sufficiently small $\varepsilon$, this probability is comparable to $\varepsilon^s$, with constants now also depending on the subset. This is a visit by the trace, not the event that the growing hull swallows $z$.

## Depends on

- [Existence of the chordal SLE trace](rohde-schramm-existence-of-sle-trace.md)

## Proof depends on

- [Koebe's quarter theorem](../../../Analysis/complex-analysis/geometric-function-theory/koebe-quarter-theorem/koebe-quarter.md)
- [Itô's formula](../../stochastic-calculus/it-s-formula/ito-formula.md)

## Proof sketch

Before $z$ is swallowed, the conformal radius at $z$ is comparable to $\operatorname{Im} g_t(z)/|g_t'(z)|$ (up to a fixed normalization) and to its distance to the boundary of the unbounded component, by Koebe's theorem. Use the decrease of the logarithm of the conformal radius as a clock. In this clock the angle of $g_t(z)-W_t$ evolves as a diffusion killed at the endpoints of $(0,\pi)$. The killed diffusion's survival estimate in Beffara's proof supplies the exponent $s$ of the radius drop and the angular factor $(\sin\arg z)^{8/\kappa-1}$. Comparing the Euclidean disk with the radius drop changes multiplicative constants only. The estimate is for the small interior disks displayed above; it does not extrapolate a power law to disks of arbitrary radius.

## Sources

- V. Beffara, [*The dimension of the SLE curves*](https://doi.org/10.1214/07-AOP364), Ann. Probab. 36 (2008), 1421–1452, §2, Proposition 4 and Corollary 5 in $D=\mathbb H$ from $0$ to $\infty$, including (2.1) and the stopping argument after (2.8); [arXiv:math/0211322v3](https://arxiv.org/abs/math/0211322v3).
