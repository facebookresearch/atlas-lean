# Dimension-free spectral gap of the preconditioned Crank-Nicolson sampler

The preconditioned Crank-Nicolson Metropolis-Hastings chain for posteriors with Gaussian priors has, under the two conditions on the potential below, a spectral gap bounded below uniformly in the dimension of the discretization, unlike random-walk Metropolis in the scaling described after the theorem.

**Theorem (Hairer–Stuart–Vollmer).** Let $\gamma=N(0,\mathcal{C})$ be a Gaussian measure on a separable Hilbert space $H$ with eigenpairs $(\lambda_i^2,e_i)$ of $\mathcal{C}$, let $\mu(dx)\propto\exp(-\Phi(x))\gamma(dx)$, and for $m\ge1$ let $P_m$ be the orthogonal projection onto $\mathrm{span}(e_1,\dots,e_m)$, $\gamma_m$ the law of $\sum_{i\le m}\lambda_i\xi_ie_i$ with i.i.d. standard normal $\xi_i$, and $\mu_m(dx)\propto\exp(-\Phi(P_mx))\gamma_m(dx)$. For $\delta\in(0,\tfrac12]$ and $\rho=1-(1-2\delta)^{1/2}$ let $\mathcal{P}$ (respectively $\mathcal{P}_m$) be the pCN Metropolis–Hastings kernel targeting $\mu$ (respectively $\mu_m$), with proposal $(1-\rho)x+\sqrt{2\delta}\,\xi$, $\xi\sim\gamma$ (respectively $\gamma_m$), and acceptance probability $\alpha(x,z)=\min\{1,\exp(\Phi(x)-\Phi(z))\}$. Assume:

1. $\exp(-\Phi)$ is $\gamma$-integrable, and for every $\kappa>0$ there is $M_\kappa$ with $\sup_{x\ne y\in B_r(0)}|\Phi(x)-\Phi(y)|/\|x-y\|\le M_\kappa e^{\kappa r}$ for all $r>0$;
2. there are $R>0$, $\alpha_l>-\infty$, $r_0>0$ and $a\in(\tfrac12,1)$ such that, with $r(s)=r_0s^a$ satisfying $r(s)\le2\rho s$ for $s\ge R$, $\inf_{z\in B_{r(\|x\|)}((1-\rho)x)}\alpha(x,z)>e^{\alpha_l}$ for all $\|x\|\ge R$.

Then $\mu$ and each $\mu_m$ are the unique invariant measures of $\mathcal{P}$ and $\mathcal{P}_m$, and the $L^2(\mu)$ spectral gap of $\mathcal{P}$ and the $L^2(\mu_m)$ spectral gaps of $\mathcal{P}_m$ are bounded below by a common positive constant independent of $m$. Moreover, there are a weighted distance-like cost $\tilde d$ on $H$, from the weak Harris theorem, and $\tilde n\ge1$ with $\tilde d(\nu_1\mathcal{P}^{\tilde n},\nu_2\mathcal{P}^{\tilde n})\le\frac12\tilde d(\nu_1,\nu_2)$ and $\tilde d(\nu_1\mathcal{P}_m^{\tilde n},\nu_2\mathcal{P}_m^{\tilde n})\le\frac12\tilde d(\nu_1,\nu_2)$ for all probability measures $\nu_1,\nu_2$ on $H$ (respectively on $P_mH$) and all $m$, where $\tilde d$ also denotes the associated optimal transport cost between probability measures.

The approximation $\mu_m$ evaluates $\Phi$ at the projection, $\exp(-\Phi(P_mx))\gamma_m(dx)$; it is not in general the marginal of $\mu$ on $P_mH$, which would average $\exp(-\Phi)$ over the omitted coordinates. Separately, for the Gaussian target $\Phi=0$ on a weighted sequence space, random-walk Metropolis with the Gaussian proposal $x+(s\,m^{-a})^{1/2}\xi$, $\xi\sim\gamma_m$, of variance $s\,m^{-a}$ in each whitened coordinate $x_i/\lambda_i$, $s>0$, $a\in[0,1)$, has spectral gap tending to zero faster than any negative power of $m$, while pCN satisfies the theorem.

## Expansion

Recall the pCN kernel and its reversibility with respect to the posterior. Construct a Lyapunov function and a distance $d$ for which the kernel is contracting on small sets of a weak Harris theorem, using a coupling of proposals and lower bounds on acceptance that are uniform in $N$. Apply the weak Harris theorem to get Wasserstein contraction, and convert it into an $L^2$ spectral gap using reversibility. Prove degeneration of the random-walk Metropolis gap by showing its acceptance probability vanishes.

## Depends on

- [The pCN method is reversible for the posterior](../../function-space-mcmc/is-reversible-pcn-mh-kernel.md)

## Proof depends on

- [The pCN method is reversible for the posterior](../../function-space-mcmc/is-reversible-pcn-mh-kernel.md)

## Sources

- M. Hairer, A. M. Stuart and S. J. Vollmer, *Spectral gaps for a Metropolis–Hastings algorithm in infinite dimensions*, Annals of Applied Probability 24(6) (2014), 2455–2490, Section 2, <https://doi.org/10.1214/13-AAP982>.
