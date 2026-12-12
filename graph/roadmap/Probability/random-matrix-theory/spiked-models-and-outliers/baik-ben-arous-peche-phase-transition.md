# Baik-Ben Arous-Péché phase transition

For complex Gaussian sample covariance matrices with one spiked population eigenvalue, the largest sample eigenvalue undergoes a phase transition from Tracy-Widom to Gaussian fluctuations at an explicit threshold.

**Theorem (Baik, Ben Arous and Péché).** For each $N$ let $p=p(N)$ and $g_N=\sqrt{p/N}$, with $g_N$ in a compact subset of $(0,1]$. Let $Y$ be an $N\times p$ matrix whose rows are independent centred proper complex Gaussian vectors with covariance $\Sigma=\operatorname{diag}(\ell_N,1,\dots,1)$, $\ell_N>0$, and let $\lambda_{\max}$ be the largest eigenvalue of $S=N^{-1}Y^*Y$. Let $F_{\mathrm{GUE}}$ and $F_{\mathrm{GOE}}$ be the Tracy-Widom distribution functions of the largest eigenvalue of the Gaussian unitary and orthogonal ensembles.

1. If there is $\delta>0$ with $\inf_N\ell_N>0$ and $\ell_N\le1+g_N-\delta$ for all $N$, then

$$
P\Big(\big(\lambda_{\max}-(1+g_N)^2\big)\frac{g_N^{1/3}}{(1+g_N)^{4/3}}N^{2/3}\le x\Big)\to F_{\mathrm{GUE}}(x).
$$

2. If there is $\delta>0$ with $1+g_N+\delta\le\ell_N$ and $\sup_N\ell_N<\infty$, then with $\mu_N=\ell_N\big(1+\frac{g_N^2}{\ell_N-1}\big)$ and $\sigma_N^2=\ell_N^2\big(1-\frac{g_N^2}{(\ell_N-1)^2}\big)$,

$$
P\Big(\sqrt N\,\frac{\lambda_{\max}-\mu_N}{\sigma_N}\le x\Big)\to\Phi(x).
$$

3. If $\ell_N=1+g_N$, the limit in 1 holds with $F_{\mathrm{GUE}}$ replaced by $F_{\mathrm{GOE}}(x)^2$.

## Expansion

The joint eigenvalue density of $S$ for complex Gaussian data with a finite-rank perturbation of the identity is a biorthogonal ensemble whose correlation kernel admits a double contour integral representation (via the HCIZ integral). Steepest-descent analysis of this kernel near the edge produces the Airy kernel below the threshold, a Gaussian (finite GUE) kernel above it, and the deformed kernels at criticality. Pages needed: the HCIZ-based eigenvalue density of spiked complex Wishart matrices, the contour-integral kernel and its saddle-point asymptotics.

## Depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)
- [Edge universality for Wigner matrices (Tracy–Widom $F_1$ and $F_2$)](../../point-processes/determinantal-spectral-processes/wigner-edge-universality-tracy-widom.md)

## Proof depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)
- [Edge universality for Wigner matrices (Tracy–Widom $F_1$ and $F_2$)](../../point-processes/determinantal-spectral-processes/wigner-edge-universality-tracy-widom.md)
- [Johnstone's Tracy–Widom limit](../../high-dimensional-probability/johnstone-largest-eigenvalue-tracy-widom.md)
- [Harish-Chandra-Itzykson-Zuber integral formula](../classical-ensembles-and-exact-formulas/harish-chandra-itzykson-zuber-integral.md)
- [Spiked Wigner model and the BBP spectral phase transition](../../../StatisticalMechanics/spin-glasses/amp-and-bayes-optimal-inference/spiked-wigner-model-and-bbp-spectral-transition.md)

## Sources

- J. Baik, G. Ben Arous and S. Péché, Phase transition of the largest eigenvalue for nonnull complex sample covariance matrices, Annals of Probability 33(5) (2005), 1643-1697, Theorem 1.1 and equation (24) (F_1=F_GOE^2), <https://doi.org/10.1214/009117905000000233>
