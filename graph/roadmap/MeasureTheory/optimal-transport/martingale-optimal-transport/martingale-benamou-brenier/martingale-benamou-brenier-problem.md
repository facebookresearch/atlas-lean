# The martingale Benamou–Brenier problem and stretched Brownian motion

Let $\mu, \nu$ be probability measures on $\mathbb R^d$ with finite second moments in convex order, $\int \varphi\,d\mu \le \int \varphi\,d\nu$ for every convex $\varphi : \mathbb R^d \to \mathbb R$. Write $\gamma^d$ for the standard Gaussian measure on $\mathbb R^d$ and $\gamma^d_s$ for the centered Gaussian with covariance $s\,\mathrm{Id}$.

- The *martingale Benamou–Brenier problem* is

    $$MT(\mu, \nu) = \sup E\Big[\int_0^1 \mathrm{tr}(\sigma_t)\,dt\Big],$$

    over filtered probability spaces carrying a $d$-dimensional [Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md) $B$ and an $\mathbb R^{d \times d}$-valued progressive process $\sigma$ such that $M_t = M_0 + \int_0^t \sigma_s\,dB_s$ is a martingale with $M_0 \sim \mu$ and $M_1 \sim \nu$.

- Its *static* version is

    $$WT(\mu, \nu) = \sup \int \mu(dx) \sup_{q \in \Pi(\pi_x, \gamma^d)} \int m \cdot b\,q(dm, db),$$

    over kernels $(\pi_x)$ with $\int y\,\pi_x(dy) = x$ and $\int \mu(dx)\,\pi_x = \nu$, where $\Pi(\pi_x, \gamma^d)$ is the set of couplings.

- An optimizer $M^*$ of $MT(\mu, \nu)$, unique in law, is the *stretched Brownian motion* from $\mu$ to $\nu$, and $[\mu, \nu]^M_t = \mathrm{law}(M^*_t)$, $t \in [0, 1]$, is the *martingale displacement interpolation*.
- A continuous martingale $M$ is a *standard stretched Brownian motion* from $\mu$ to $\nu$ if there are a probability measure $\alpha$ on $\mathbb R^d$ and a convex $F : \mathbb R^d \to \mathbb R$ with $\nabla F$ pushing $\alpha * \gamma^d$ forward to $\nu$, such that $M_t = E[\nabla F(B_1) \mid \mathcal F_t]$ and $M_0 \sim \mu$, for a Brownian motion $B$ with $B_0 \sim \alpha$.

## Depends on

- [Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Sources

- J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, "Martingale Benamou–Brenier: a probabilistic perspective", *The Annals of Probability* 48(5):2258–2289, 2020, <https://doi.org/10.1214/20-AOP1422>, read from arXiv:1708.04869v2, the copy that the second author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/>: Section 1.2, (MBB), Definitions 1.6 and 1.8; Section 2, (2.1) and (WOT).
