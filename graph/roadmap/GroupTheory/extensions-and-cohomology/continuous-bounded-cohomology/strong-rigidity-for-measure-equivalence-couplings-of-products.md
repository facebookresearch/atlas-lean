# Strong rigidity for measure equivalence couplings of products

Let $\Gamma_1,\ldots,\Gamma_n$ be torsion-free members of the class $\mathcal C$, put $\Gamma=\Gamma_1\times\cdots\times\Gamma_n$, let $\Lambda=\Lambda_1\times\cdots\times\Lambda_n$ be a [product](../../group-basics/products-and-standard-examples/direct-product-of-groups.md) of nontrivial torsion-free countable [groups](../../../GroupTheory/group-basics/group.md), and let $(\Sigma,m)$ be a measure equivalence coupling of $\Gamma$ with $\Lambda$ for which $\Lambda$ [acts](../../permutation-groups/group-actions/group-action.md) irreducibly on $\Gamma\backslash\Sigma$. Suppose also that one of the following holds:

1. the coupling index satisfies $[\Lambda : \Gamma]_\Sigma \ge 1$, or
2. the $\Gamma$-action on $\Lambda\backslash\Sigma$ is irreducible.

Then, after renumbering the factors, there are [group isomorphisms](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) $f_i \colon \Lambda_i \to \Gamma_i$ such that, writing $f=\prod_i f_i \colon \Lambda \to \Gamma$, the coupling index $[\Lambda:\Gamma]_\Sigma$ equals $1$ and a single measurable set $Y \subseteq \Sigma$ is a fundamental domain for both the $\Gamma$- and the $\Lambda$-action and satisfies $\lambda Y = f(\lambda) Y$ for every $\lambda \in \Lambda$.

## Depends on

- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Isomorphism of groups](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Group](../../../GroupTheory/group-basics/group.md)
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Expansion

- Define $\mathcal C$ as the class of countable [groups](../../../GroupTheory/group-basics/group.md) $\Delta$ for which the second [bounded cohomology](continuous-bounded-cohomology-of-locally-compact-groups.md) $H^2_{\mathrm b}(\Delta,\pi)$ is nonzero for at least one mixing unitary representation $\pi$ of $\Delta$ on a separable [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md); here $\pi$ is mixing when $\langle\pi(\delta)u,v\rangle\to0$ as $\delta$ leaves every finite subset of $\Delta$, for all vectors $u,v$ (Monod and Shalom, 2006, Definition 2.15, p. 839).
- Define a measure equivalence coupling of countable groups $\Gamma$ and $\Lambda$ as a standard [measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) space $(\Sigma, m)$ on which $\Gamma$ and $\Lambda$ both act preserving $m$, the two actions commuting with each other, such that each group has a fundamental domain in $\Sigma$ whose measure is finite and positive (Monod and Shalom, 2006, Definition 1.15, p. 831, and §2.1, p. 834).
- Define the coupling index of a measure equivalence coupling $(\Sigma, m)$ of $\Gamma$ with $\Lambda$ as $[\Gamma : \Lambda]_\Sigma = m(\Lambda\backslash\Sigma)/m(\Gamma\backslash\Sigma)$, where $\Gamma\backslash\Sigma$ and $\Lambda\backslash\Sigma$ carry the measures restricted from $m$ to fundamental domains (Monod and Shalom, 2006, §2.1, p. 834, and Definition 2.10, p. 836).
- Define an action of a product $\Gamma_1 \times \cdots \times \Gamma_n$ on a finite measure space to be irreducible when leaving out any one factor still gives an ergodic action: for each $j$, the product $\Gamma'_j = \prod_{i \neq j} \Gamma_i$ of the other factors acts ergodically (Monod and Shalom, 2006, Definition 2.16, p. 839).
- Define, for a measure equivalence coupling $(\Sigma, m)$ of countable groups $\Lambda$ and $\Gamma$ and a [coefficient $\Gamma$-module](banach-g-module-and-coefficient-module.md) $(\pi, E)$, the induced $\Lambda$-module $\Sigma I_\Gamma^\Lambda \pi$: its elements are the [measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) maps $f \colon \Sigma \to E$ with $f(\gamma x)=\pi(\gamma)f(x)$ for all $\gamma\in\Gamma$ such that the function $x\mapsto\|f(x)\|_E$, which descends to $\Gamma\backslash\Sigma$, is square-integrable there, and $\Lambda$ acts by $(\lambda f)(x)=f(\lambda^{-1}x)$ (Monod and Shalom, 2006, §4, equation (6), p. 852).
- Prove that for every measure equivalence coupling $(\Sigma, m)$ of countable groups $\Lambda$ and $\Gamma$ and every separable coefficient $\Gamma$-module $(\pi, E)$ the induction map $H^2_{\mathrm b}(\Gamma, \pi) \to H^2_{\mathrm b}(\Lambda, \Sigma I_\Gamma^\Lambda \pi)$ is injective (Monod and Shalom, 2006, Theorem 4.4, p. 853).
- Prove that for a measure equivalence coupling $(\Sigma, m)$ of $\Gamma = \Gamma_1 \times \cdots \times \Gamma_n$, each $\Gamma_i$ torsion-free and in $\mathcal C$, with a product $\Lambda = \Lambda_1 \times \cdots \times \Lambda_{n'}$ of nontrivial countable groups, one can find a surjection $t \colon \{1,\ldots,n\} \to \{1,\ldots,n'\}$ and a $\Gamma$-fundamental domain $Y \subseteq \Sigma$ satisfying $\Lambda'_{t(i)} Y \subseteq \Gamma'_i Y$ for every $i$, a prime marking the product of the remaining factors (Monod and Shalom, 2006, Proposition 5.1 and its proof, pp. 857–859).
- Prove that for such a coupling in which $\Lambda = \Lambda_1 \times \cdots \times \Lambda_n$ has the same number $n$ of factors, $t$ can be taken [bijective](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md) with $\Lambda_{t(i)} Y \subseteq \Gamma_i Y$ for every $i$, and each $\Lambda_j$ then lies in $\mathcal C$ (Monod and Shalom, 2006, Proposition 5.1, p. 857).
- Prove that if $(\Sigma, m)$ is an ergodic measure equivalence coupling of $\Gamma = \Gamma_1 \times \cdots \times \Gamma_n$ with $\Lambda = \Lambda_1 \times \cdots \times \Lambda_n$, and $Y$, $X$ are fundamental domains for the $\Gamma$- and $\Lambda$-actions with $\Lambda_i Y \subseteq \Gamma_i Y$ and $\Gamma_i X \subseteq \Lambda_i X$ for all $i$, then for each $i$ the space of ergodic components of the $\Gamma'_i \times \Lambda'_i$-action on $\Sigma$, with the measure projected from the restriction of $m$ to $\Gamma_i Y$, is a measure equivalence coupling of $\Gamma_i$ with $\Lambda_i$ (Monod and Shalom, 2006, §5.1, proof of Theorem 1.16, pp. 859–860).

## Sources
- Nicolas Monod and Yehuda Shalom, *Orbit equivalence rigidity and bounded cohomology*, Ann. of Math. (2) 164 (2006), no. 3, 825–878, [DOI 10.4007/annals.2006.164.825](https://doi.org/10.4007/annals.2006.164.825), read in the publisher's open copy at <https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n3-p02.pdf> (SHA-256 b57930c5d7fac89f5291c273fbeda0bf33a87ab9ce018cd17f3afbab2a9f2b0c): Theorem 2.17 (p. 839) with its proof in §5.1; Definitions 1.15 (p. 831), 2.10 (p. 836), 2.15 and 2.16 (p. 839); Theorem 4.4 (p. 853); Proposition 5.1 (p. 857; its proof on p. 858 uses that each $\Lambda_j$ is nontrivial, which the statement above assumes explicitly) and the proof of Theorem 1.16 in §5.1 (pp. 859–860).
