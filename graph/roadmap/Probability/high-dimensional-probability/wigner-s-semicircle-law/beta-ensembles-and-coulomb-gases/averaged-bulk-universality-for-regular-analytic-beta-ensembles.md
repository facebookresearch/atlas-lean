# Averaged bulk universality for one-cut regular analytic beta-ensembles

For a real-analytic potential with one-cut regular equilibrium density, second derivative bounded below and growth faster than $(2 + \alpha)\log|x|$, and every $\beta > 0$, the $n$-point correlation functions of a one-dimensional $\beta$-ensemble, averaged over energy windows of length $2N^{-1+k}$ around a bulk energy and rescaled by the equilibrium density, agree in the limit with those of the Gaussian $\beta$-ensemble at any bulk energy.

Let $\beta > 0$ and let $V : \mathbb{R} \to \mathbb{R}$ be real analytic such that, for some $W \ge 0$ and some $\alpha > 0$,

$$
\inf_{x \in \mathbb{R}} V''(x) \ge -2W, \qquad V(x) > (2 + \alpha)\log(1 + |x|) \quad \text{for all sufficiently large } |x|.
$$

Assume that the [equilibrium measure](frostman-variational-characterization-equilibrium-measure.md) $\mu_V$ of $V$, the minimizer of the [weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md) $I_V$, has a density $\rho_V$ supported on a single interval $[A, B]$, and that $V$ is **regular** in the sense of Kuijlaars and McLaughlin, which the source recalls as follows: $\rho_V$ is positive on $(A, B)$, and there are constants $s_A, s_B > 0$ with

$$
\rho_V(t) = s_A \sqrt{t - A}\,\bigl(1 + O(t - A)\bigr) \ \text{ as } t \to A^+, \qquad \rho_V(t) = s_B \sqrt{B - t}\,\bigl(1 + O(B - t)\bigr) \ \text{ as } t \to B^-.
$$

For every $N$ for which the density of the [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md) $\mathbb{P}_{N,\beta,V}$ is integrable, let $\rho_n^{(N)}$ be its $n$-point [correlation functions](beta-ensemble-correlation-functions.md), and let $\rho_{\mathrm{Gauss},n}^{(N)}$ be those of the [Gaussian $\beta$-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md), whose equilibrium density is the [semicircle density](../semicircle-pdfreal.md) $\rho_{\mathrm{sc}}(x) = \frac{1}{2\pi}\sqrt{(4 - x^2)_+}$.

Then for every $E \in (A, B)$, every $E'$ with $|E'| < 2$, every $n \ge 1$, every smooth compactly supported $O : \mathbb{R}^n \to \mathbb{R}$ and every $0 < k \le \frac12$, with $s := N^{-1+k}$,

$$
\lim_{N \to \infty} \int_{\mathbb{R}^n} O(\alpha_1, \dots, \alpha_n) \Biggl[ \int_{E-s}^{E+s} \frac{dx}{2s}\, \frac{1}{\rho_V(E)^n}\, \rho_n^{(N)}\Bigl(x + \frac{\alpha_1}{N \rho_V(E)}, \dots, x + \frac{\alpha_n}{N \rho_V(E)}\Bigr) - \int_{E'-s}^{E'+s} \frac{dx}{2s}\, \frac{1}{\rho_{\mathrm{sc}}(E')^n}\, \rho_{\mathrm{Gauss},n}^{(N)}\Bigl(x + \frac{\alpha_1}{N \rho_{\mathrm{sc}}(E')}, \dots, x + \frac{\alpha_n}{N \rho_{\mathrm{sc}}(E')}\Bigr) \Biggr] d\alpha_1 \cdots d\alpha_n = 0.
$$

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Correlation functions of a one-dimensional beta-ensemble](beta-ensemble-correlation-functions.md)
- [Weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [The Gaussian β-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Semicircle density](../semicircle-pdfreal.md)

## Proof depends on

- [Optimal bulk rigidity for one-cut regular analytic beta-ensembles](optimal-bulk-rigidity-for-regular-analytic-beta-ensembles.md)
- [Local equilibrium of log-gases: optimal rigidity implies bulk gap universality](local-equilibrium-and-bulk-gap-universality-from-rigidity.md)

## Sources

- P. Bourgade, L. Erdős and H.-T. Yau, *Bulk universality of general $\beta$-ensembles with non-convex potential*, J. Math. Phys. 53 (2012), no. 9, 095221, [DOI](https://doi.org/10.1063/1.4751478); read in [arXiv:1201.2283v2](https://arxiv.org/abs/1201.2283v2): §1, equations (1.1)–(1.5), pp. 2–3; Theorem 1.2 and the paragraph after it, p. 4.
- P. Bourgade, L. Erdős and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), no. 6, 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752); read in [arXiv:1104.2272v5](https://arxiv.org/abs/1104.2272v5), Theorem 2.1 and Corollary 2.2, pp. 5–6, on which the proof relies.
