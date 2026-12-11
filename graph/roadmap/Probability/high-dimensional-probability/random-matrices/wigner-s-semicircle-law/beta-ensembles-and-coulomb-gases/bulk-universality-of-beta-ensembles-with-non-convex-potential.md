# Averaged bulk universality for one-cut regular analytic beta-ensembles

For every $\beta>0$, the bulk correlation functions of a one-cut regular analytic beta-ensemble in the confining class below, averaged over shrinking energy windows, agree after rescaling with those of the Gaussian beta-ensemble.

Let $\beta>0$ and let $V:\mathbb R\to\mathbb R$ be real analytic. Assume $\inf_{x\in\mathbb R} V''(x)\ge -2W$ for some $W\ge0$ and impose the growth condition of the [general one-dimensional beta-ensemble](general-one-dimensional-beta-ensemble.md):

$$
\liminf_{|x|\to\infty}\frac{V(x)}{\log|x|}>\max(2,2/\beta).
$$

This is the subcase of the source's logarithmic growth regime in which the linked model supplies a probability law for every $N\ge1$. Assume that the [equilibrium measure](frostman-variational-characterization-equilibrium-measure.md) minimizing the [weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md) $I_V$ has density $\rho_V$ supported on a single interval $[A,B]$, and that $V$ is regular in the sense of Kuijlaars and McLaughlin. In particular $\rho_V$ is positive on $(A,B)$ and has square-root edges in the sense of (1.4) of Bourgade–Erdős–Yau: for some $s_A,s_B>0$,

$$
\rho_V(t)=s_A\sqrt{t-A}\bigl(1+O(t-A)\bigr)\quad(t\to A^+),\qquad
\rho_V(t)=s_B\sqrt{B-t}\bigl(1+O(B-t)\bigr)\quad(t\to B^-).
$$

The strict exterior Frostman condition is also required: $U_{\mu_V}(x)+V(x)/2>c_V$ for all $x\notin[A,B]$, where $U_{\mu_V}(x)=-\int\log|x-y|\,d\mu_V(y)$ and $c_V$ is the constant value of $U_{\mu_V}+V/2$ on $[A,B]$.

Let $\rho_n^{(N)}$ and $\rho_{\mathrm{Gauss},n}^{(N)}$ be the $n$-point [correlation functions](beta-ensemble-correlation-functions.md) of the ensemble with potential $V$ and of the [Gaussian beta-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md), respectively. The Gaussian equilibrium density is the [semicircle density](../semicircle-pdfreal.md) $\rho_{\mathrm{sc}}$.

For every $E\in(A,B)$, $E'\in(-2,2)$, integer $n\ge1$, smooth compactly supported $O:\mathbb R^n\to\mathbb R$, and fixed $0<k\le1/2$, use integers $N\ge n$, put $s=N^{-1+k}$, and write $d\boldsymbol\alpha=d\alpha_1\cdots d\alpha_n$. Then

$$
\lim_{N\to\infty}\int_{\mathbb R^n} O(\boldsymbol\alpha)\left[
\int_{E-s}^{E+s}\frac{\rho_n^{(N)}\bigl(x+\alpha_1/(N\rho_V(E)),\ldots,x+\alpha_n/(N\rho_V(E))\bigr)}{2s\,\rho_V(E)^n}\,dx
-
\int_{E'-s}^{E'+s}\frac{\rho_{\mathrm{Gauss},n}^{(N)}\bigl(x+\alpha_1/(N\rho_{\mathrm{sc}}(E')),\ldots,x+\alpha_n/(N\rho_{\mathrm{sc}}(E'))\bigr)}{2s\,\rho_{\mathrm{sc}}(E')^n}\,dx
\right]d\boldsymbol\alpha=0.
$$

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Correlation functions of a one-dimensional beta-ensemble](beta-ensemble-correlation-functions.md)
- [Weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)
- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)
- [The Gaussian beta-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Semicircle density](../semicircle-pdfreal.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Optimal bulk rigidity for one-cut regular analytic beta-ensembles](optimal-bulk-rigidity-for-regular-analytic-beta-ensembles.md)

The proof also uses the local Gibbs comparison in the regular analytic setting and the passage from joint gap averages to energy-averaged marginal correlations.

## Expansion

Link the local Gibbs comparison with the regular, possibly nonconvex potential and with the macroscopic and optimal rigidity hypotheses of (1.7)–(1.8). The [local relaxation comparison with a Gaussian reference](local-equilibrium-and-bulk-gap-universality-from-rigidity.md) records its uniformly convex precursor, not the whole regular-analytic implication. Separately state the passage from the joint gap statistics in (2.4)–(2.5) to the energy-averaged marginal formulation, using the proof route cited after (2.6) in the convex-case source.

## Sources

- P. Bourgade, L. Erdős and H.-T. Yau, *Bulk universality of general $\beta$-ensembles with non-convex potential*, J. Math. Phys. 53 (2012), 095221, [DOI](https://doi.org/10.1063/1.4751478); read in [arXiv:1201.2283v2](https://arxiv.org/abs/1201.2283v2), (1.1)–(1.5), pp. 2–3, and Theorem 1.2 and its proof reference, p. 4. The page specializes its growth hypothesis to the linked confining class.
- P. Bourgade, L. Erdős and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752); read in [arXiv:1104.2272v5](https://arxiv.org/abs/1104.2272v5), (2.4)–(2.6) and the proof reference preceding Corollary 2.2, pp. 5–6, for the separate correlation-function step.
- A. B. J. Kuijlaars and K. T.-R. McLaughlin, *Generic behavior of the density of states in random matrix theory and equilibrium problems in the presence of real analytic external fields*, Comm. Pure Appl. Math. 53 (2000), 736–785, [published abstract](https://explore.openaire.eu/search/publication?pid=10.1002%2F%28sici%291097-0312%28200006%2953%3A6%3C736%3A%3Aaid-cpa2%3E3.0.co%3B2-5), conditions (i)–(iii), with their external field equal to $V/2$ in the weighted-energy convention above.
