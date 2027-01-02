# Edge of regular beta-ensembles and the stochastic Airy spectrum

For a regular one-cut $C^4$ potential normalized at the left edge and $\beta \ge 1$, the rescaled smallest particles of the $\beta$-ensemble converge in distribution to the smallest eigenvalues of the stochastic Airy operator.

Let $\beta \ge 1$ and $m \in \mathbb{N}$ be fixed, and let $\Lambda_1 < \dots < \Lambda_m$ be the $m$ smallest eigenvalues of the stochastic Airy operator $-\partial_{xx} + x + \frac{2}{\sqrt{\beta}}\, b'_x$ on $\mathbb{R}_+$, where $b'_x$ is white noise. Let $V \in C^4(\mathbb{R})$ be a regular one-cut potential with the convexity bound $\inf V'' \ge -2W$ and the growth condition $V(x) > (2 + \alpha)\ln(1 + |x|)$ of the regular-one-cut-potentials page, whose equilibrium density is supported on a single interval with left endpoint $A$ and is normalized at the left edge. Let $\lambda_1 \le \dots \le \lambda_N$ be the particles of the $\beta$-ensemble with potential $V$. Then, in distribution as $N \to \infty$,

$$
(\pi N)^{2/3} (\lambda_1 - A, \dots, \lambda_m - A) \longrightarrow (\Lambda_1, \dots, \Lambda_m).
$$

## Depends on

- [General one-dimensional beta-ensemble with confining potential](../beta-ensembles-and-coulomb-gases/general-one-dimensional-beta-ensemble.md)
- [Regular one-cut potentials, classical locations and the left-edge normalization](regular-one-cut-potentials-and-classical-edge-locations.md)
- [Stochastic Airy edge limit of the Gaussian beta-ensembles](stochastic-airy-edge-limit-of-gaussian-beta-ensembles.md)

## Proof depends on

- [Edge universality for beta-ensembles](edge-universality-for-beta-ensembles.md)
- [Stochastic Airy edge limit of the Gaussian beta-ensembles](stochastic-airy-edge-limit-of-gaussian-beta-ensembles.md)

## Expansion

The source obtains the statement by taking the Gaussian potential as the second potential in the edge universality theorem for $\beta$-ensembles and then applying the stochastic Airy limit of the Gaussian $\beta$-ensembles. The steps to write out are:

1. **Scaling constant:** the factor $(\pi N)^{2/3}$ comes from a change of scale. The Gaussian ensemble whose semicircle has radius $2$ has edge density $\frac{1}{\pi}\sqrt{t}\,(1 + O(t))$ and edge scale $N^{2/3}$ in the stochastic Airy limit. Multiplying lengths by $\pi^{-2/3}$ makes the edge coefficient $1$, as in the normalization $\rho(t) = \sqrt{t}\,(1 + O(t))$ used here, and so changes the edge scale to $\pi^{2/3} N^{2/3} = (\pi N)^{2/3}$. The source prints $(N/2)^{2/3}$, which does not agree with this normalization.
2. **Comparison step:** relate the centering by the edge $A$ to the classical locations $\gamma_j$ used by the universality comparison with a rescaled Gaussian potential.

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Section 2.1, Corollary 2.2 (theorem numbers here and on the neighbouring pages are those of arXiv:1306.5728v2).
- J. A. Ramírez, B. Rider, and B. Virág, *Beta ensembles, stochastic Airy spectrum, and a diffusion*, J. Amer. Math. Soc. 24 (2011), no. 4, 919–944, [DOI](https://doi.org/10.1090/S0894-0347-2011-00703-0), Theorem 1.1.
