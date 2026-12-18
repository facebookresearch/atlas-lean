# Orbit equivalence superrigidity for products up to commensurability

Let $\Gamma_1$ and $\Gamma_2$ be torsion-free countable [groups](../../../GroupTheory/group-basics/group.md) with $H^2_{\mathrm b}(\Gamma_i, \ell^2(\Gamma_i)) \neq 0$, let $\Gamma = \Gamma_1 \times \Gamma_2$ be their [direct product](../../group-basics/products-and-standard-examples/direct-product-of-groups.md), and let $(X, \mu)$ be an essentially free [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)-preserving $\Gamma$-space that is irreducible: both $\Gamma_1$ and $\Gamma_2$ act ergodically on $X$. Let $(Y,\nu)$ be an essentially free, mildly mixing, probability measure-preserving action of a countable group $\Lambda$, and suppose that the $\Gamma$- and $\Lambda$-actions are orbit equivalent. Then:

1. $\Gamma$ has a finite [index](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md) [subgroup](../../../GroupTheory/group-basics/subgroup.md) $\Gamma_0$ that maps onto each factor $\Gamma_1$, $\Gamma_2$, and $\Lambda$ has a finite [normal subgroup](../../../GroupTheory/group-basics/normal-subgroup.md) $N$ of order $[\Gamma : \Gamma_0]$ fitting into an [exact sequence](../../../Algebra/modules/exact-sequence-groups.md) $1 \to N \to \Lambda \to \Gamma_0 \to 1$; and
2. up to an [automorphism](../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md) of $\Gamma$, the $\Gamma$-action on $(X,\mu)$ is isomorphic to the $\Gamma$-space induced from the action of $\Gamma_0 \cong \Lambda/N$ on $(N\backslash Y,\nu)$.

## Depends on

- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)
- [Normal subgroup](../../../GroupTheory/group-basics/normal-subgroup.md)
- [Index of a subgroup](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Automorphism group](../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)
- [Group](../../../GroupTheory/group-basics/group.md)
- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Strong rigidity for measure equivalence couplings of products](strong-rigidity-for-measure-equivalence-couplings-of-products.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Stabilizer of a point under a group action](../../permutation-groups/group-actions/stabilizer-group-action.md)
- [Orbit of a point under a group action](../../permutation-groups/group-actions/orbit.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Group](../../../GroupTheory/group-basics/group.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Left Regular Representation](../../../Analysis/not-yet-classified/isomorphism-of-free-group-factors/left-regular-representation.md)

## Expansion

- Define a probability $\Gamma$-space as a standard probability space $(X, \mu)$ with a [measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $\mu$-preserving action of a countable [group](../../../GroupTheory/group-basics/group.md) $\Gamma$ that is essentially free, meaning that almost every point has trivial [stabiliser](../../permutation-groups/group-actions/stabilizer-group-action.md) (Monod and Shalom, 2006, the convention before Definition 1.4, p. 826).
- Define a probability $\Gamma$-space $(X, \mu)$ and a probability $\Lambda$-space $(Y, \nu)$ to be orbit equivalent when there is a measurable isomorphism $F \colon X \to Y$ taking the [orbit](../../permutation-groups/group-actions/orbit.md) $\Gamma x$ onto the orbit $\Lambda F(x)$, that is, $F(\Gamma x) = \Lambda F(x)$, for almost every $x \in X$ (Monod and Shalom, 2006, Definition 1.4, p. 826).
- Define a measure-preserving action of $\Lambda$ on $(Y, \nu)$ to be mildly mixing when it has no nontrivial recurrent set: if a measurable $A \subseteq Y$ is neither null nor co-null, then $\nu(\lambda_i A \,\triangle\, A)$ does not tend to $0$ along any sequence $(\lambda_i)$ in $\Lambda$ that eventually leaves every finite subset of $\Lambda$ (Monod and Shalom, 2006, Definition 1.8, p. 828).
- Define, for a countable group $\Gamma$, a subgroup $\Lambda$ of finite index and a probability $\Lambda$-space $(Y,\nu)$, the induced $\Gamma$-space: divide $\Gamma \times Y$ by the $\Lambda$-action $\lambda(\gamma,y)=(\lambda\gamma,\lambda y)$, scale the measure by $1/[\Gamma:\Lambda]$, and let $\Gamma$ act by $\gamma_1(\gamma_2,y)=(\gamma_2\gamma_1^{-1},y)$, which passes to the quotient (Monod and Shalom, 2006, Example 2.13(ii), p. 837).
- Define $\mathcal C$ as the class of countable groups $\Delta$ for which $H^2_{\mathrm b}(\Delta,\pi)$ is nonzero for at least one mixing unitary representation $\pi$ of $\Delta$ on a separable [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md); here $\pi$ is mixing when $\langle\pi(\delta)u,v\rangle\to0$ as $\delta$ leaves every finite subset of $\Delta$, for all vectors $u,v$ (Monod and Shalom, 2006, Definition 2.15, p. 839).
- Define a measure equivalence coupling of countable groups $\Gamma$ and $\Lambda$ as a standard [measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) space $(\Sigma, m)$ on which $\Gamma$ and $\Lambda$ both act preserving $m$, the two actions commuting with each other, such that each group has a fundamental domain in $\Sigma$ whose measure is finite and positive (Monod and Shalom, 2006, Definition 1.15, p. 831, and §2.1, p. 834).
- Define the coupling index of a measure equivalence coupling $(\Sigma, m)$ of $\Gamma$ with $\Lambda$ as $[\Gamma : \Lambda]_\Sigma = m(\Lambda\backslash\Sigma)/m(\Gamma\backslash\Sigma)$, where $\Gamma\backslash\Sigma$ and $\Lambda\backslash\Sigma$ carry the measures restricted from $m$ to fundamental domains (Monod and Shalom, 2006, §2.1, p. 834, and Definition 2.10, p. 836).
- Define, for a measure equivalence coupling $(\Sigma, m)$ of $\Gamma$ with $\Lambda$, the opposite coupling $\check\Sigma$ of $\Lambda$ with $\Gamma$ as the same space with its $\Lambda \times \Gamma$-action obtained through $\Lambda \times \Gamma \cong \Gamma \times \Lambda$ (Monod and Shalom, 2006, §2.1, paragraph before Definition 2.9, pp. 835–836).
- Define, for a measure equivalence coupling $(\Sigma, m)$ of $\Gamma$ with $\Lambda$ and its opposite coupling $\check\Sigma$, the composed self-coupling $\Omega = \Sigma \times_\Lambda \check\Sigma$ of $\Gamma$: the quotient of $\Sigma \times \check\Sigma$ by the diagonal $\Lambda$-action, with the two commuting $\Gamma$-actions $A_1$ and $A_2$ coming from the two factors and the measure restricted from $m \otimes m$ to a fundamental domain for $\Lambda$ (Monod and Shalom, 2006, Definition 2.9, p. 836).
- Prove that the left regular representation of a countable group $\Delta$ on $\ell^2(\Delta)$ is mixing (stated without proof in Monod and Shalom, 2006, §2.2, remark after Definition 2.15, p. 839).
- Prove that if $(\Sigma, m)$ is a measure equivalence coupling of countable groups $\Gamma$ and $\Lambda$, $\Delta < \Gamma$ is a subgroup and $\Omega = \Sigma \times_\Lambda \check\Sigma$, then mild mixing of the $\Lambda$-action on $\Gamma\backslash\Sigma$ together with ergodicity of the $\Delta$-action on $\Lambda\backslash\Sigma$ makes the $A_i(\Delta)$-action on $A_j(\Gamma)\backslash\Omega$ ergodic for all $i \neq j$ (Monod and Shalom, 2006, Lemma 6.5, p. 864).
- Prove that every torsion-free countable group in $\mathcal C$ has only infinite conjugacy classes apart from that of the identity (Monod and Shalom, 2006, Proposition 7.11, p. 874).
- Prove that if every nontrivial conjugacy class of a [group](../../../GroupTheory/group-basics/group.md) $\Gamma$ is infinite, then the Dirac mass at the identity is the only [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\Gamma$ invariant under conjugation (stated without proof in Monod and Shalom, 2006, Lemma 6.4, p. 864).
- Prove that if $(Z, \zeta)$ is a measure equivalence coupling of countable groups $\Gamma$ and $\Lambda$, $E \subseteq Z$ is a fundamental domain for $\Gamma$, and the associated cocycle $\Lambda \times E \to \Gamma$ is cohomologous to a cocycle taking values essentially in a subgroup $\Gamma_0 < \Gamma$, then $\Gamma_0$ has finite index in $\Gamma$ (Monod and Shalom, 2006, Lemma 6.1, p. 863).

## Sources
- Nicolas Monod and Yehuda Shalom, *Orbit equivalence rigidity and bounded cohomology*, Ann. of Math. (2) 164 (2006), no. 3, 825–878, [DOI 10.4007/annals.2006.164.825](https://doi.org/10.4007/annals.2006.164.825), read in the publisher's open copy at <https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n3-p02.pdf> (SHA-256 b57930c5d7fac89f5291c273fbeda0bf33a87ab9ce018cd17f3afbab2a9f2b0c): Theorem 1.10, pp. 828–829, deduced in §2.2 from Theorems 2.12, 2.20 and 2.20* with the proof of the latter two in §6.2; Definitions 1.4 (p. 826), 1.8 (p. 828), 1.15 (p. 831), 2.9 and 2.10 (p. 836) and 2.15 (p. 839); Example 2.13(ii) (p. 837); Lemmas 6.1 (p. 863), 6.4 and 6.5 (p. 864); Proposition 7.11 (p. 874).
