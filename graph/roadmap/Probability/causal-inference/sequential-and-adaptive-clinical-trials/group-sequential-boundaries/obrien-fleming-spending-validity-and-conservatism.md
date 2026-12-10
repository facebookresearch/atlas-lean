# Validity and early-look conservatism of O'Brien–Fleming spending

The O'Brien–Fleming spending function is a continuous, strictly increasing alpha-spending function that vanishes faster than any power of information time near zero, spending strictly less early Type I error than both linear and Pocock-type spending functions.

**Theorem.** For any significance level $\alpha \in (0, 1)$, let $\alpha_{\mathrm{OF}}^*$ be the [O'Brien–Fleming alpha-spending function](obrien-fleming-alpha-spending-function.md) and let $\alpha_{\mathrm{P}}^*(t) = \alpha \ln(1 + (e - 1)t)$ be the [Pocock-type spending function](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/group-sequential-designs-and-alpha-spending/pocock-spending.md).

**1. (Valid spending function.)** $\alpha_{\mathrm{OF}}^*$ is continuous and strictly increasing on $[0, 1]$ with $\alpha_{\mathrm{OF}}^*(0) = 0$ and $\alpha_{\mathrm{OF}}^*(1) = \alpha$, so it is an [alpha-spending function](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/group-sequential-designs-and-alpha-spending/is-alpha-spending-function.md) for level $\alpha$.

**2. (Rapid vanishing near $t = 0$.)** For every real $m > 0$, $\lim_{t \to 0^+} t^{-m} \alpha_{\mathrm{OF}}^*(t) = 0$, since Mills' ratio gives for every $t \in (0, 1]$

$$\alpha_{\mathrm{OF}}^*(t) \le \sqrt{\frac{2}{\pi}}\,\frac{\sqrt{t}}{z_{\alpha/2}}\,e^{-z_{\alpha/2}^2 / (2 t)}.$$

**3. (Early-look conservatism.)** There exists $t_0 \in (0, 1)$ (depending on $\alpha$) such that for all $t \in (0, t_0)$, $\alpha_{\mathrm{OF}}^*(t) < \alpha t < \alpha_{\mathrm{P}}^*(t)$.

**Proof sketch.** As $t$ increases on $(0, 1]$, $z_{\alpha/2}/\sqrt{t}$ strictly decreases to $z_{\alpha/2}$, so $2(1 - \Phi(z_{\alpha/2}/\sqrt{t}))$ is continuous and strictly increasing to $2(1 - \Phi(z_{\alpha/2})) = \alpha$. Applying the Gaussian tail bound $1 - \Phi(u) \le \phi(u)/u$ for $u > 0$ at $u = z_{\alpha/2}/\sqrt{t}$ yields the upper bound displayed in (2), which vanishes faster than any power $t^m$ as $t \to 0^+$, proving continuity at $0$ and (2). Strict concavity of $\alpha_{\mathrm{P}}^*$ on $[0, 1]$ with endpoints $0$ and $\alpha$ gives $\alpha t < \alpha_{\mathrm{P}}^*(t)$ for all $t \in (0, 1)$, while (2) with $m = 1$ yields $\alpha_{\mathrm{OF}}^*(t) < \alpha t$ on $(0, t_0)$, proving (3).

## Depends on

- [O'Brien–Fleming alpha-spending function](obrien-fleming-alpha-spending-function.md)
- [Alpha-spending function](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/group-sequential-designs-and-alpha-spending/is-alpha-spending-function.md)
- [Pocock-type spending function](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/group-sequential-designs-and-alpha-spending/pocock-spending.md)

## Proof depends on

- [O'Brien–Fleming alpha-spending function](obrien-fleming-alpha-spending-function.md)
- [Pocock-type spending function](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/group-sequential-designs-and-alpha-spending/pocock-spending.md)

## Sources

- K. K. G. Lan and D. L. DeMets, "Discrete sequential boundaries for clinical trials", *Biometrika* 70(3) (1983), 659–663, Section 3, <https://doi.org/10.1093/biomet/70.3.659>.
- C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to Clinical Trials*, Chapman & Hall/CRC (2000), Chapter 7, <https://doi.org/10.1201/9780367805326>.
