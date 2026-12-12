# Posterior rates for Dirichlet mixtures of normal densities

When the truth is itself a normal location mixture with compactly supported mixing distribution, Dirichlet mixtures of normals give posteriors contracting in Hellinger distance at a nearly parametric rate.

**Theorem (Ghosal–van der Vaart).** Fix $0<\underline\sigma<\overline\sigma<\infty$ and consider densities $p_{F,\sigma}=\phi_\sigma*F$ on $\mathbb{R}$, $\phi_\sigma(x)=\sigma^{-1}\phi(x/\sigma)$, with $\sigma\in[\underline\sigma,\overline\sigma]$. Let the true density be $p_0=p_{F_0,\sigma_0}$ where $F_0([-k_0,k_0])=1$ for some $k_0<\infty$ and $\sigma_0\in[\underline\sigma,\overline\sigma]$. Let the prior be $F\sim\mathrm{DP}(\alpha)$, where the finite base measure $\alpha$ has a continuous positive density on an interval containing $[-k_0,k_0]$ and satisfies, for constants $b,\delta>0$,

$$
\alpha\bigl(\{z:|z|>t\}\bigr)\lesssim e^{-b\,t^{\delta}}\qquad\text{for all }t>0,
$$

and, independently, $\sigma$ with a continuous positive density on an interval containing $\sigma_0$ inside $[\underline\sigma,\overline\sigma]$. Then for a sufficiently large constant $M$, in $P_0^n$-probability,

$$
\Pi\Bigl(p:h(p,p_0)>M\frac{(\log n)^{\kappa}}{\sqrt n}\ \Big|\ X_1,\dots,X_n\Bigr)\to0,\qquad\kappa=\max\Bigl(\frac2\delta,\frac12\Bigr)+\frac12 ,
$$

where $h$ is the Hellinger distance. In particular $\kappa=1$ when $\delta\ge4$ (for example a compactly supported base measure) and $\kappa=3/2$ for a normal base measure.

The nearly parametric rate rests on two facts: Hellinger metric entropy of order $(\log(1/\varepsilon))^2$ for normal mixtures with mixing distributions on a compact set (moment matching with $O(\log(1/\varepsilon))$ atoms), and the base-measure tail condition, which controls the prior mass of mixing distributions placing more than a given positive amount of mass outside an interval growing like $(\log n)^{2/\delta}$.

## Expansion

Prove entropy bounds for $\{\phi_\sigma*F\}$ with $F$ supported in a compact set: approximate $F$ by a discrete distribution with $O(\log(1/\varepsilon))$ atoms matching moments, giving entropy $O((\log(1/\varepsilon))^2)$. Prove the prior-mass lower bound on Kullback–Leibler neighbourhoods using the Dirichlet process probability of small Dirichlet-type neighbourhoods of such discrete approximants. Apply the general contraction theorem with $\varepsilon_n=(\log n)^\kappa/\sqrt n$.

## Depends on

- [Marginal density of a Gaussian location mixture](../empirical-bayes-and-tweedie-s-formula/gaussian-mixture-density.md)
- [Dirichlet process](../dirichlet-process/dirichlet-process.md)
- [Ghosal-Ghosh-van der Vaart posterior contraction theorem](../foundations-and-posterior-asymptotics/ghosal-ghosh-van-der-vaart-contraction-theorem.md)

## Proof depends on

- [Marginal density of a Gaussian location mixture](../empirical-bayes-and-tweedie-s-formula/gaussian-mixture-density.md)
- [Dirichlet process](../dirichlet-process/dirichlet-process.md)
- [Ghosal-Ghosh-van der Vaart posterior contraction theorem](../foundations-and-posterior-asymptotics/ghosal-ghosh-van-der-vaart-contraction-theorem.md)

## Sources

- S. Ghosal and A. W. van der Vaart, *Entropies and rates of convergence for maximum likelihood and Bayes estimation for mixtures of normal densities*, Annals of Statistics 29(5) (2001), 1233–1263, Theorem 5.1 and Remark 5.1, <https://doi.org/10.1214/aos/1013203452>.
