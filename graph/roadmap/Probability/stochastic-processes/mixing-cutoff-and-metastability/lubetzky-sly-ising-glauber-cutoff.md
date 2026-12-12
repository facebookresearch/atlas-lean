# Lubetzky-Sly cutoff for Glauber dynamics of the high-temperature Ising model

Glauber dynamics for the Ising model on large tori exhibits cutoff throughout the regime of strong spatial mixing, at time $(d/2\lambda)\log n$ where $\lambda$ is the infinite-volume spectral gap.

**Theorem (Lubetzky–Sly).** Fix $d\ge1$, an inverse temperature $\beta\ge0$ and an external field $h$ such that the nearest-neighbour ferromagnetic Ising model on $\mathbb Z^d$ satisfies strong spatial mixing: there are $C,m>0$ such that for every finite box $\Lambda\subset\mathbb Z^d$, every $\Delta\subseteq\Lambda$, and all boundary conditions $\tau,\tau'$ on $\partial\Lambda$ differing at a single site $y$, the marginals on $\Delta$ of the finite-volume Gibbs measures $\mu^\tau_\Lambda$ and $\mu^{\tau'}_\Lambda$ are within total variation $Ce^{-m\operatorname{dist}(y,\Delta)}$ (for $d=2$ and $h=0$ this holds for all $\beta<\beta_c$). Let $\Lambda_n=(\mathbb Z/n\mathbb Z)^d$ with periodic boundary conditions and consider continuous-time heat-bath Glauber dynamics on $\Lambda_n$, in which each site carries an independent rate-one Poisson clock and, when it rings, its spin is resampled from the conditional Gibbs law given its neighbours; let $d_n(t)$ be the total-variation distance to the Gibbs measure from the worst initial configuration. Let $\mu$ be the unique infinite-volume Gibbs measure, $\mathcal L$ the generator of the same dynamics on $\mathbb Z^d$ and $\mathcal E(f,f)=\langle f,-\mathcal Lf\rangle_{L^2(\mu)}$ its Dirichlet form on local functions, and let $\lambda_\infty=\inf\{\mathcal E(f,f)/\operatorname{Var}_\mu(f):f\text{ local},\ \operatorname{Var}_\mu(f)\ne0\}$, the spectral gap of $-\mathcal L$ in $L^2(\mu)$; under strong spatial mixing $\lambda_\infty>0$. Then there is a constant $C$ such that for every $\varepsilon\in(0,1)$ and all large $n$,

$$t_{\mathrm{mix}}^{(n)}(\varepsilon)=\frac{d}{2\lambda_\infty}\log n+O_\varepsilon(\log\log n),$$

so the dynamics exhibits total-variation cutoff at $(d/2\lambda_\infty)\log n=(2\lambda_\infty)^{-1}\log|\Lambda_n|$ with window $O(\log\log n)$.

## Expansion

Define strong spatial mixing and the infinite-volume spectral gap of Glauber dynamics. Establish an L^1 to L^2 reduction showing that, after a burn-in of order log log n, the dynamics restricted to small blocks is close to a product of nearly independent block dynamics. Use the spectral gap to compute the decay of single-site magnetizations, which gives the lower bound by a distinguishing statistic. Combine with log-Sobolev control on blocks for the matching upper bound.

## Depends on

- [Cutoff for a family of distance profiles](../../markov-chains/mixing-times-and-card-shuffling/mixing-times-of-markov-chains/has-cutoff.md)
- [Gibbs specifications and the general DLR equation](../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md)

## Proof depends on

- [Cutoff for a family of distance profiles](../../markov-chains/mixing-times-and-card-shuffling/mixing-times-of-markov-chains/has-cutoff.md)
- [Spectral gap of a finite Markov kernel, in Dirichlet-form terms](../../markov-chains/dirichlet-forms/spectral-gap.md)
- [Log-Sobolev inequality with the log-Sobolev constant](../../markov-chains/dirichlet-forms/log-sobolev-constant-mul-entropy-functio.md)

## Sources

- E. Lubetzky and A. Sly, Cutoff for the Ising model on the lattice, Inventiones Mathematicae 191 (2013), 719-755, Theorems 1 and 2, <https://doi.org/10.1007/s00222-012-0404-5>.
