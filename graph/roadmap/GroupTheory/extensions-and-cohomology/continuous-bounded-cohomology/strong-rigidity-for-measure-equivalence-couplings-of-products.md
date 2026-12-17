# Strong rigidity for measure equivalence couplings of products

Let $\Gamma_1, \ldots, \Gamma_n$ be torsion-free groups in the class $\mathcal C$, and let $(\Sigma, m)$ be a measure equivalence coupling of $\Gamma = \Gamma_1 \times \cdots \times \Gamma_n$ with a product $\Lambda = \Lambda_1 \times \cdots \times \Lambda_n$ of torsion-free countable groups such that the $\Lambda$-action on $\Gamma\backslash\Sigma$ is irreducible. Assume that either

1. the coupling index satisfies $[\Lambda : \Gamma]_\Sigma \ge 1$, or
2. the $\Gamma$-action on $\Lambda\backslash\Sigma$ is irreducible.

Then, after permuting the indices, there are [group isomorphisms](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) $f_i \colon \Lambda_i \to \Gamma_i$ such that, with $f = \prod_i f_i \colon \Lambda \to \Gamma$, one has $[\Lambda : \Gamma]_\Sigma = 1$ and there is a common fundamental domain $Y \subseteq \Sigma$ for the $\Gamma$- and $\Lambda$-actions with $\lambda Y = f(\lambda) Y$ for all $\lambda \in \Lambda$.

## Depends on

- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Group isomorphism](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Expansion

- Define the class $\mathcal C$ as the class of countable groups $\Delta$ admitting a mixing unitary representation $\pi$ on a separable [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) with $H^2_{\mathrm b}(\Delta, \pi) \neq 0$, where a unitary representation is mixing when all its matrix coefficients vanish at infinity (Monod and Shalom, 2007, arXiv:math/0703165v1, Definition 2.15).
- Define a measure equivalence coupling of countable groups $\Gamma$ and $\Lambda$ as a standard measure space $(\Sigma, m)$ with commuting measure-preserving $\Gamma$- and $\Lambda$-actions, each admitting a fundamental domain of finite positive measure (Monod and Shalom, 2007, arXiv:math/0703165v1, Definition 1.15).
- Define the coupling index of a measure equivalence coupling $(\Sigma, m)$ of $\Gamma$ with $\Lambda$ as $[\Gamma : \Lambda]_\Sigma = m(\Lambda\backslash\Sigma)/m(\Gamma\backslash\Sigma)$, where $\Gamma\backslash\Sigma$ and $\Lambda\backslash\Sigma$ carry the measures restricted from $m$ to fundamental domains (Monod and Shalom, 2007, arXiv:math/0703165v1, Definition 2.10 and §2.1).
- Define an action of a product $\Gamma_1 \times \cdots \times \Gamma_n$ on a probability space to be irreducible when for every $1 \le j \le n$ the subproduct $\Gamma'_j = \prod_{i \neq j} \Gamma_i$ acts ergodically (Monod and Shalom, 2007, arXiv:math/0703165v1, Definition 2.16).
- Define, for a measure equivalence coupling $(\Sigma, m)$ of countable groups $\Lambda$ and $\Gamma$ and a [coefficient $\Gamma$-module](banach-g-module-and-coefficient-module.md) $(\pi, E)$, the induced $\Lambda$-module $\Sigma I_\Gamma^\Lambda \pi$ as the space of $\Gamma$-equivariant [measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) maps $f \colon \Sigma \to E$ whose $\Gamma$-invariant norm function $\|f\|_E$ lies in $L^2(\Gamma\backslash\Sigma)$, with $\Lambda$ acting by translation on $\Sigma$ (Monod and Shalom, 2007, arXiv:math/0703165v1, §4, equation (6)).
- Prove that for every measure equivalence coupling $(\Sigma, m)$ of countable groups $\Lambda$ and $\Gamma$ and every separable coefficient $\Gamma$-module $(\pi, E)$ the induction map $H^2_{\mathrm b}(\Gamma, \pi) \to H^2_{\mathrm b}(\Lambda, \Sigma I_\Gamma^\Lambda \pi)$ is injective (Monod and Shalom, 2007, arXiv:math/0703165v1, Theorem 4.4).
- Prove that for a product $\Gamma = \Gamma_1 \times \cdots \times \Gamma_n$ of countable groups and a separable coefficient $\Gamma$-module $E$ there is an isomorphism $H^2_{\mathrm b}(\Gamma, E) \cong \bigoplus_{i=1}^n H^2_{\mathrm b}(\Gamma_i, E^{\Gamma'_i})$, where $E^{\Gamma'_i}$ is the subspace of vectors fixed by $\Gamma'_i = \prod_{j \neq i} \Gamma_j$ (used without proof in Monod and Shalom, 2007, arXiv:math/0703165v1, Theorem 3.7, citing M. Burger and N. Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, and N. Monod, *Continuous bounded cohomology of locally compact groups*, Lecture Notes in Math. 1758, Springer, 2001).
- Prove that if $(\Sigma, m)$ is a measure equivalence coupling of $\Gamma = \Gamma_1 \times \cdots \times \Gamma_n$, with every $\Gamma_i$ torsion-free and in $\mathcal C$, with $\Lambda = \Lambda_1 \times \cdots \times \Lambda_{n'}$ for countable groups $\Lambda_j$, then there are a surjective map $t \colon \{1, \ldots, n\} \to \{1, \ldots, n'\}$ and a fundamental domain $Y \subseteq \Sigma$ for the $\Gamma$-action with $\Lambda'_{t(i)} Y \subseteq \Gamma'_i Y$ for all $i$, where primes denote the subproducts of the other factors (Monod and Shalom, 2007, arXiv:math/0703165v1, Proposition 5.1).
- Prove that if $(\Sigma, m)$ is a measure equivalence coupling of $\Gamma = \Gamma_1 \times \cdots \times \Gamma_n$, with every $\Gamma_i$ torsion-free and in $\mathcal C$, with $\Lambda = \Lambda_1 \times \cdots \times \Lambda_n$ for countable groups $\Lambda_j$ (the same number $n$ of factors), then there are a bijection $t$ of $\{1, \ldots, n\}$ and a fundamental domain $Y \subseteq \Sigma$ for the $\Gamma$-action with $\Lambda_{t(i)} Y \subseteq \Gamma_i Y$ for all $i$, and every $\Lambda_j$ is in $\mathcal C$ (Monod and Shalom, 2007, arXiv:math/0703165v1, Proposition 5.1).
- Prove that if $(\Sigma, m)$ is an ergodic measure equivalence coupling of $\Gamma = \Gamma_1 \times \cdots \times \Gamma_n$ with $\Lambda = \Lambda_1 \times \cdots \times \Lambda_n$, and $Y$, $X$ are fundamental domains for the $\Gamma$- and $\Lambda$-actions with $\Lambda_i Y \subseteq \Gamma_i Y$ and $\Gamma_i X \subseteq \Lambda_i X$ for all $i$, then for each $i$ the space of ergodic components of the $\Gamma'_i \times \Lambda'_i$-action on $\Sigma$, with the measure projected from the restriction of $m$ to $\Gamma_i Y$, is a measure equivalence coupling of $\Gamma_i$ with $\Lambda_i$ (Monod and Shalom, 2007, arXiv:math/0703165v1, §5.1, proof of Theorem 1.16).

## Sources

- Nicolas Monod and Yehuda Shalom, *Orbit equivalence rigidity and bounded cohomology*, Ann. of Math. (2) 164 (2006), no. 3, 825–878, [DOI 10.4007/annals.2006.164.825](https://doi.org/10.4007/annals.2006.164.825); [arXiv:math/0703165v1](https://arxiv.org/abs/math/0703165v1) (2007), read; published as Ann. of Math. (2) 164 (2006), 825–878, same numbering: Theorem 2.17 with its proof in §5.1, Definitions 1.15, 2.10, 2.15 and 2.16, Theorems 3.7 and 4.4, Proposition 5.1 and the proof of Theorem 1.16.
