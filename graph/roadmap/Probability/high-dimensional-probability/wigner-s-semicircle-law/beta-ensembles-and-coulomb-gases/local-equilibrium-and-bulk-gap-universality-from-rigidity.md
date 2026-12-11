# Local equilibrium of log-gases: optimal rigidity implies bulk gap universality

For a one-dimensional $\beta$-ensemble whose points obey the optimal bulk rigidity estimate, the local gap statistics in the bulk are those of the Gaussian $\beta$-ensemble once rescaled by the equilibrium density: the uniqueness of local Gibbs measures of the log-gas.

This node covers the second step of the Bourgade–Erdős–Yau proof of bulk universality. Let $\beta > 0$ and let $V$ be a potential for which the [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md) $\mathbb{P}_{N,\beta,V}$ has an equilibrium density $\rho_V$ ([equilibrium measure](frostman-variational-characterization-equilibrium-measure.md) of the [weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)) supported on a single interval $[A, B]$, and whose increasingly ordered points satisfy, for $\gamma_k$ the classical locations $\int_{-\infty}^{\gamma_k}\rho_V = k/N$,

- the macroscopic rigidity estimate: for every $\varepsilon > 0$ there are $c_1, c_2 > 0$ with $\mathbb{P}_{N,\beta,V}(\exists k : |\lambda_k - \gamma_k| \ge \varepsilon) \le c_1 e^{-c_2 N}$ for all $N$; and
- the optimal bulk rigidity estimate: for all $a, \varepsilon > 0$ there are $\delta, c_1, c_2 > 0$ with $\mathbb{P}_{N,\beta,V}(|\lambda_k - \gamma_k| > N^{-1+\varepsilon}) \le c_1 e^{-c_2 N^\delta}$ for all $N$ and $aN \le k \le (1 - a)N$.

The node's result is that the averaged bulk gap statistics of $\mathbb{P}_{N,\beta,V}$ at an energy $E \in (A, B)$ then agree in the limit with those of the [Gaussian $\beta$-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md) at any $E' \in (-2, 2)$, in the form stated on [Bulk gap universality for beta-ensembles with uniformly convex analytic potential](bulk-gap-universality-for-convex-analytic-beta-ensembles.md), with $\rho_{\mathrm{sc}}$ the [semicircle density](../semicircle-pdfreal.md). The source states the scope of this step in Bourgade, Erdős and Yau (2012), p. 4: "Theorem 1.2 follows immediately from the rigidity estimates, (1.7), (1.8), and the uniqueness of local Gibbs measure, i.e., Theorem 2.1 and Corollary 2.2 in [6]. We note that the proof of the latter results in Section 4 of [6] uses only the rigidity estimate, given in Theorem 3.1 of [6], as an input."

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [The Gaussian β-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Semicircle density](../semicircle-pdfreal.md)

## Proof depends on

None.

## Expansion

A good expansion states this step as a theorem with exactly the hypotheses the source's §§4–5 use, and links pages for:

1. **Local equilibrium measures** (§4.1, equations (4.1)–(4.6)): for $K = N^k$ consecutive internal points $x$ with the external points $y$ frozen as boundary conditions, the conditional measure $\mu_y$ and the relaxation measure $\mu_y^\tau$, which adds a quadratic confinement of strength $\tau^{-1}$ around the classical locations.
2. **Good boundary conditions** (equation (4.7), Lemma 4.1): boundary configurations close to the classical locations have overwhelming probability, by the rigidity estimates.
3. **Local relaxation** (Proposition 4.2, estimate (4.16)): the gap statistics of $\mu_y$ and $\mu_y^\tau$ agree, by a Dirichlet form bound from the local relaxation flow argument of Erdős, Schlein, Yau and Yin (Ann. Inst. H. Poincaré Probab. Stat. 48 (2012), Theorem 4.3), as the source cites it.
4. **Comparison with a reference measure** (§4, Theorem 4.4; §5, Proposition 4.5): after rescaling, the gap statistics of $\mu_y^{\hat\tau}$ agree with those of a reference measure $\sigma_\theta^{\hat\tau}$ that depends on $V$ only through the local density.

Combining Theorem 4.4 with Proposition 4.2 gives the gap universality for $K = N^k$, $0 < k \le \frac12$ (proof of Theorem 2.1, p. 31). The source's Corollary 2.2 then gives the energy-averaged correlation functions. Transport maps (Bekerman–Figalli–Guionnet) give another route to local universality, see [Bulk gap universality for beta-ensembles via approximate transport maps](transport-map-bulk-gap-universality-for-beta-ensembles.md).

## Sources

- P. Bourgade, L. Erdős and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), no. 6, 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752); read in [arXiv:1104.2272v5](https://arxiv.org/abs/1104.2272v5): §4, equations (4.1)–(4.7), Lemma 4.1, Proposition 4.2, Theorem 4.4, Proposition 4.5 and the proof of Theorem 2.1, pp. 23–31; §5, pp. 31–47.
- P. Bourgade, L. Erdős and H.-T. Yau, *Bulk universality of general $\beta$-ensembles with non-convex potential*, J. Math. Phys. 53 (2012), no. 9, 095221, [DOI](https://doi.org/10.1063/1.4751478); read in [arXiv:1201.2283v2](https://arxiv.org/abs/1201.2283v2): the rigidity estimates (1.7)–(1.8) and the paragraph after Theorem 1.2, pp. 3–4.
