# Posterior characterization of normalized random measures with independent increments

Given a sample from a normalized completely random measure, the posterior is, conditionally on one latent variable, the normalization of the sum of an exponentially tilted completely random measure and independent jumps at the observed values.

**Theorem (James–Lijoi–Prünster).** Let $\mathbb{X}$ be Polish, $\alpha$ a finite diffuse measure on $\mathbb{X}$ with $\alpha(\mathbb{X})>0$, and $\rho$ a measure on $(0,\infty)$ with $\int_0^\infty\min(1,s)\rho(ds)<\infty$ and $\rho((0,\infty))=\infty$. Let $\tilde\mu$ be the completely random measure with Lévy intensity $\rho(ds)\alpha(dx)$ and no deterministic component, so $0<\tilde\mu(\mathbb{X})<\infty$ almost surely, and $P=\tilde\mu/\tilde\mu(\mathbb{X})$. Put $\psi(u)=\alpha(\mathbb{X})\int_0^\infty(1-e^{-us})\rho(ds)$ and $\tau_m(u)=\int_0^\infty s^me^{-us}\rho(ds)$. Let $n\ge1$ and, conditionally on $\tilde\mu$, let $X_1,\dots,X_n$ be independent with common law $P$, with distinct values $X_1^*,\dots,X_k^*$ of multiplicities $n_1,\dots,n_k$. Then there is a random variable $U_n>0$ whose conditional law given $X_1,\dots,X_n$ has Lebesgue density

$$
f_{U_n\mid X}(u)\propto u^{n-1}e^{-\psi(u)}\prod_{j=1}^{k}\tau_{n_j}(u),\qquad u>0,
$$

such that, conditionally on $U_n=u$ and $X_1,\dots,X_n$, $\tilde\mu\overset{d}{=}\tilde\mu_u+\sum_{j=1}^kJ_j\delta_{X_j^*}$, where $\tilde\mu_u$ is a completely random measure with intensity $e^{-us}\rho(ds)\alpha(dx)$, and $J_1,\dots,J_k$ are independent of $\tilde\mu_u$ and of each other, $J_j$ having the law $s^{n_j}e^{-us}\rho(ds)/\tau_{n_j}(u)$ on $(0,\infty)$. The posterior of $P$ is the law of this sum divided by its total mass. For the law of $\tilde\mu$ it isn't enough that $X_1,\dots,X_n$ are i.i.d. $P$ given $P$: such a sample can still depend on the total mass $\tilde\mu(\mathbb{X})$. For the posterior of $P$ this makes no difference.

The jump laws are given relative to $\rho$, which need not have a Lebesgue density. For $\rho(ds)=s^{-1}e^{-s}ds$ the measure $P$ is the Dirichlet process with base $\alpha$, and integrating out $U_n$ recovers Ferguson's conjugacy.

## Expansion

Define homogeneous completely random measures, their Laplace functionals and the normalization. Introduce the latent variable through the gamma identity $T^{-n}=\Gamma(n)^{-1}\int_0^\infty u^{n-1}e^{-uT}du$ for the total mass $T$. Compute the joint law of the data and $\tilde\mu$ by Palm calculus for Poisson random measures, yielding the tilted intensity and the fixed jumps. Derive the density of $U_n$ by integrating out $\tilde\mu$, and the predictive distribution as a mixture of $\alpha/\alpha(\mathbb{X})$ and the observed atoms.

## Depends on

- [Dirichlet process](../dirichlet-process/dirichlet-process.md)

## Proof depends on

- [Dirichlet process](../dirichlet-process/dirichlet-process.md)

## Sources

- L. F. James, A. Lijoi and I. Prünster, *Posterior analysis for normalized random measures with independent increments*, Scandinavian Journal of Statistics 36(1) (2009), 76–97, Theorem 1, <https://doi.org/10.1111/j.1467-9469.2008.00609.x>.
