# Homogeneous bounded bar cochain complex

For a discrete group $\Gamma$ and a normed $\mathbb{R}[\Gamma]$-module $V$, the homogeneous bounded bar complex $C^\bullet_b(\Gamma, V)$ consists of $\ell^\infty$-bounded maps $\Gamma^{n+1} \to V$ with the standard alternating coboundary.

**Definition.** Let $\Gamma$ be a discrete group and let $V$ be a normed $\mathbb{R}[\Gamma]$-module. For each integer $n \ge 0$, let $C^n(\Gamma, V)$ denote the real vector space of all functions $f \colon \Gamma^{n+1} \to V$, equipped with the left $\Gamma$-action

$$
(g \cdot f)(g_0, \dots, g_n) = g \cdot f(g^{-1}g_0, \dots, g^{-1}g_n),
$$

and define the $\ell^\infty$-norm (allowing $+\infty$)

$$
\|f\|_\infty = \sup_{(g_0, \dots, g_n) \in \Gamma^{n+1}} \|f(g_0, \dots, g_n)\|_V.
$$

The space of **bounded homogeneous $n$-cochains** is

$$
C^n_b(\Gamma, V) = \{f \in C^n(\Gamma, V) \mid \|f\|_\infty < \infty\}.
$$

The **homogeneous coboundary operator** $\delta^n \colon C^n(\Gamma, V) \to C^{n+1}(\Gamma, V)$ is given by

$$
(\delta^n f)(g_0, \dots, g_{n+1}) = \sum_{i=0}^{n+1} (-1)^i f(g_0, \dots, \widehat{g_i}, \dots, g_{n+1}).
$$

The $\Gamma$-invariant subcomplex $C^\bullet_b(\Gamma, V)^\Gamma$ is given in each degree by

$$
C^n_b(\Gamma, V)^\Gamma = \{f \in C^n_b(\Gamma, V) \mid g \cdot f = f \text{ for all } g \in \Gamma\}.
$$

## Depends on

- [Normed and dual group modules](normed-and-dual-group-modules.md)

## Proof depends on

None.

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 1, Section 1.1 and Section 1.4.
