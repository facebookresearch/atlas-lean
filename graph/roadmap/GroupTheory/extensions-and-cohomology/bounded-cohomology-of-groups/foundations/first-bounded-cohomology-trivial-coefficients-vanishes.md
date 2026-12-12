# Vanishing of first bounded cohomology with trivial real coefficients

For every discrete group $\Gamma$, the first bounded cohomology with trivial real coefficients vanishes: $H^1_b(\Gamma, \mathbb{R}) = 0$.

**Lemma.** For every discrete group $\Gamma$, $H^1_b(\Gamma, \mathbb{R}) = 0$.

**Proof.** Let $f \in Z^1_b(\Gamma, \mathbb{R})^\Gamma$ be a bounded $\Gamma$-invariant homogeneous $1$-cocycle. Setting $\psi(g) = f(1, g)$ for $g \in \Gamma$, the $\Gamma$-invariance $f(g_0, g_1) = f(1, g_0^{-1}g_1)$ and cocycle identity $f(g_1, g_2) - f(g_0, g_2) + f(g_0, g_1) = 0$ yield

$$
\psi(gh) = f(1, gh) = f(1, g) + f(g, gh) = \psi(g) + \psi(h)
$$

for all $g, h \in \Gamma$. Thus $\psi \colon \Gamma \to \mathbb{R}$ is a bounded group homomorphism: $|\psi(g)| = |f(1, g)| \le \|f\|_\infty$. For every $g \in \Gamma$ and $k \in \mathbb{Z}$, $|k|\,|\psi(g)| = |\psi(g^k)| \le \|f\|_\infty$, forcing $\psi(g) = 0$. Hence $f = 0$ identically, so $Z^1_b(\Gamma, \mathbb{R})^\Gamma = 0$ and $H^1_b(\Gamma, \mathbb{R}) = 0$.

## Depends on

- [Bounded cohomology of a discrete group](bounded-cohomology-of-a-group.md)

## Proof depends on

- [Bounded cohomology of a discrete group](bounded-cohomology-of-a-group.md)

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 2, Section 2.1.
