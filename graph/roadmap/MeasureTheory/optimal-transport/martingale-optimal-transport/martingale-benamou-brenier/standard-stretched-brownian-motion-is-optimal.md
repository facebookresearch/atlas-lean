# Standard stretched Brownian motions are optimal

In the setting of the [martingale Benamou–Brenier problem](martingale-benamou-brenier-problem.md), with $\mu, \nu$ in convex order with finite second moments, every standard stretched Brownian motion from $\mu$ to $\nu$ is an optimizer of the dynamic problem, that is, it is the stretched Brownian motion from $\mu$ to $\nu$.

## Depends on

- [The martingale Benamou–Brenier problem and stretched Brownian motion](martingale-benamou-brenier-problem.md)

## Proof depends on

- [Static and dynamic martingale Benamou–Brenier problems](static-and-dynamic-martingale-benamou-brenier-problems.md)
- [Brenier's theorem](../../brenier-s-theorem/brenier.md)

## Proof route

For $A \in L^2(\mu)$ and conjugate convex functions $\varphi, \psi$, the conjugacy inequality $m \cdot b \le \varphi(m) + \psi(b)$ and the martingale constraint give the upper bound

$$WT \le \int \varphi\,d\nu - \int x \cdot A(x)\,d\mu + \int \mu(dx) \int \psi\,d(\delta_{A(x)} * \gamma^d).$$

For a standard stretched Brownian motion $M_t = f_t(B_t)$ with $f_t = \nabla F * \gamma^d_{1-t}$, taking $\varphi, \psi$ with $\nabla F(b) \cdot b = \varphi(\nabla F(b)) + \psi(b)$ almost everywhere and $A = f_0^{-1}$, which is well defined on the support of $\mu$, makes the bound equal to the objective value of $M$, so $M$ attains $WT = MT$.

## Sources

- J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, "Martingale Benamou–Brenier: a probabilistic perspective", *The Annals of Probability* 48(5):2258–2289, 2020, <https://doi.org/10.1214/20-AOP1422>, read from arXiv:1708.04869v2, the copy that the second author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/>: Section 1.3, Theorem 1.10; Section 5, its proof.
