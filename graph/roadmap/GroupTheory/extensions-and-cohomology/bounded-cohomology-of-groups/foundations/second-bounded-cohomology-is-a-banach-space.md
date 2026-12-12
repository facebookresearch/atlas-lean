# The canonical seminorm on second bounded cohomology is a Banach norm

For every discrete group $\Gamma$, the coboundary subspace $B^2_b(\Gamma, \mathbb{R})^\Gamma$ is closed in $Z^2_b(\Gamma, \mathbb{R})^\Gamma$, so the canonical quotient seminorm on $H^2_b(\Gamma, \mathbb{R})$ is a complete Banach space norm.

**Theorem (Matsumoto–Morita, 1985; Ivanov, 1987).** For every discrete group $\Gamma$, the subspace $B^2_b(\Gamma, \mathbb{R})^\Gamma$ of bounded $2$-coboundaries is closed in the Banach space $Z^2_b(\Gamma, \mathbb{R})^\Gamma$. Equivalently, the canonical quotient seminorm $\|\cdot\|_\infty$ on $H^2_b(\Gamma, \mathbb{R})$ is a norm (separating points), and $(H^2_b(\Gamma, \mathbb{R}), \|\cdot\|_\infty)$ is a Banach space.

**Proof outline.** By the Open Mapping Theorem (Banach's bounded inverse theorem), closedness of the image $\delta^1(C^1_b(\Gamma, \mathbb{R})^\Gamma)$ is equivalent to the existence of a uniform constant $C > 0$ such that every bounded $2$-coboundary $\beta = \delta^1 f \in B^2_b(\Gamma, \mathbb{R})^\Gamma$ admits a primitive $f_0 \in C^1_b(\Gamma, \mathbb{R})^\Gamma$ with $\delta^1 f_0 = \beta$ and $\|f_0\|_\infty \le C \|\beta\|_\infty$. Let $f \in C^1_b(\Gamma, \mathbb{R})^\Gamma$ satisfy $\delta^1 f = \beta$, and write $\phi(g) = f(1, g)$ (so $\phi$ is a bounded real function on $\Gamma$ with defect $D(\phi) = \|\beta\|_\infty$). Because $\phi$ is bounded, its homogenization $\bar{\phi}(g) = \lim_{n \to \infty} \phi(g^n)/n$ vanishes identically, and the homogenization bound gives $\|\phi\|_\infty = \|\phi - \bar{\phi}\|_\infty \le D(\phi)$, which equals $\|\beta\|_\infty$ (so $C = 1$ suffices). Thus $\|f\|_\infty \le \|\delta^1 f\|_\infty$ for every $f \in C^1_b(\Gamma, \mathbb{R})^\Gamma$, so $B^2_b(\Gamma, \mathbb{R})^\Gamma$ is closed and $H^2_b(\Gamma, \mathbb{R})$ is a Banach space.

## Depends on

- [Bounded cohomology of a discrete group](bounded-cohomology-of-a-group.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Bounded cohomology of a discrete group](bounded-cohomology-of-a-group.md)
- [Homogenization of a quasimorphism](../quasimorphisms-and-scl/homogenization-of-a-quasimorphism.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Lemma 2.61 and Theorem 2.50.
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 6, Corollary 6.7.
- Shigenori Matsumoto and Shigeyuki Morita, *Bounded cohomology of certain groups of homeomorphisms*, Proc. Amer. Math. Soc. 94 (1985), 539–544, [DOI 10.1090/S0002-9939-1985-0787909-6](https://doi.org/10.1090/S0002-9939-1985-0787909-6), Theorem 2.3.
- Nikolai V. Ivanov, *Foundations of the theory of bounded cohomology*, J. Soviet Math. 37 (1987), 1090–1115 (Russian original: Zap. Nauchn. Sem. LOMI 143, 1985), [DOI 10.1007/BF01086634](https://doi.org/10.1007/BF01086634).
