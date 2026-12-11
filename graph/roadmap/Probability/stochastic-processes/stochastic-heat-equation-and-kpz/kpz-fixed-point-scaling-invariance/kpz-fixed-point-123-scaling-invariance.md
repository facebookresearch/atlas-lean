# 1:2:3 scaling invariance of the KPZ fixed point

The KPZ fixed point is invariant in law under the 1:2:3 rescaling of height, space and time.

Let $\mathfrak{h}(t, x; \mathfrak{h}_0)$, for $t \ge 0$ and $x \in \mathbb{R}$, be the [KPZ fixed point](../kpz-fixed-point.md) started from $\mathfrak{h}_0 \in \mathrm{UC}$, where [$\mathrm{UC}$](../uc.md) is the space of upper semicontinuous functions $\mathbb{R} \to [-\infty, \infty)$ that are bounded above by $a + b|x|$ for some constants and are not identically $-\infty$, with the topology of local UC convergence. Fix $\alpha > 0$ and $\mathfrak{h}_0 \in \mathrm{UC}$; the profile $x \mapsto \alpha^{-1} \mathfrak{h}_0(\alpha^2 x)$ is again in $\mathrm{UC}$. Then the two processes

$$
(t, x) \mapsto \alpha\, \mathfrak{h}\bigl(\alpha^{-3} t,\; \alpha^{-2} x;\; \alpha^{-1} \mathfrak{h}_0(\alpha^2 \cdot)\bigr) \qquad\text{and}\qquad (t, x) \mapsto \mathfrak{h}(t, x; \mathfrak{h}_0)
$$

have the same finite-dimensional distributions.

## Depends on

- [KPZ fixed point](../kpz-fixed-point.md)
- [UC](../uc.md)
- [Locally UCConverges](../locally-ucconverges.md)

## Proof depends on

- [Convergence of TASEP to the KPZ fixed point](../tasep-converges-to-the-kpz-fixed-point.md)
- [Approximation of UC profiles by rescaled TASEP initial data](tasep-initial-data-approximation.md)
- [KPZ fixed point](../kpz-fixed-point.md)
- [Locally UCConverges](../locally-ucconverges.md)

## Sources

- K. Matetski, J. Quastel, and D. Remenik, [*The KPZ fixed point*](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), Acta Math. 227 (2021), 115–203. In [arXiv:1701.00018v3](https://arxiv.org/pdf/1701.00018v3), see Theorem 4.5(i) and the sentence after it, which derives (i) from Theorem 3.13 because the KPZ fixed point is a limit of the 1:2:3 rescaling (§4.3, p. 23); Definition 3.12 and Theorem 3.13 (§3.5, p. 20); the rescaled TASEP height function (3.1) and the KPZ fixed point as its limit (§3, p. 13); the state space $\mathrm{UC}$ (§3.1, pp. 13–14); and the approximation of initial data (§3.2, p. 15).
