# Montgomery pair-correlation conjecture and Dyson GUE correspondence

Montgomery's pair-correlation conjecture asserts that normalized differences between nontrivial zeros of $\zeta(s)$ have the limiting two-point correlation density $1 - (\sin(\pi u)/(\pi u))^2$, matching Dyson's bulk GUE eigenvalue correlation.

This page states two closely linked conjectures of Montgomery (1973) for the nontrivial zeros $\rho = \tfrac{1}{2} + i\gamma$ of the Riemann zeta function (Montgomery assumes the Riemann hypothesis throughout).

1. **Pair-correlation conjecture** (Montgomery 1973, equation (12)): For every pair of real numbers $\alpha < \beta$,

$$
\lim_{T \to \infty} \left(\frac{T}{2\pi}\log T\right)^{-1}
\#\left\{(0 < \gamma \le T,\; 0 < \gamma' \le T) : \frac{2\pi\alpha}{\log T} \le \gamma - \gamma' \le \frac{2\pi\beta}{\log T}\right\}
= \int_\alpha^\beta \left(1 - \left(\frac{\sin(\pi u)}{\pi u}\right)^2\right) du + \delta(\alpha, \beta),
$$

where $\gamma, \gamma'$ are counted with multiplicity and $\delta(\alpha, \beta) = 1$ if $0 \in [\alpha, \beta]$ and $\delta(\alpha, \beta) = 0$ otherwise.

2. **Form-factor conjecture** (Montgomery 1973, equation (11)): For every fixed $B \ge 1$, uniformly on $1 \le |\alpha| \le B$,

$$
\lim_{T \to \infty} F(\alpha, T) = 1.
$$

**Dyson GUE correspondence.** The conjectured two-point correlation density $K(u) = 1 - \bigl(\frac{\sin(\pi u)}{\pi u}\bigr)^2$ equals $1 - K_{\mathrm{sine}}(u, 0)^2$, where $K_{\mathrm{sine}}(u, v) = \frac{\sin(\pi(u - v))}{\pi(u - v)}$ is the bulk scaling limit of the Gaussian Unitary Ensemble (GUE) eigenvalue kernel (see the [Gaudin–Mehta sine-kernel limit](../../../../../Probability/point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)).

## Depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation form factor $F(\alpha, T)$](montgomery-form-factor.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../../../Probability/point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)

## Proof depends on

None.

## Sources

- H. L. Montgomery, *The pair correlation of zeros of the zeta function*, in *Analytic Number Theory* (St. Louis, 1972), [Proc. Symp. Pure Math. 24 (1973), 181–193](https://public.websites.umich.edu/~hlm/paircor1.pdf), Conjecture and equations (11)–(12), pp. 183–185.
- F. J. Dyson, *Statistical theory of the energy levels of complex systems. III*, [J. Math. Phys. 3 (1962), 166–175](https://doi.org/10.1063/1.1703775).
