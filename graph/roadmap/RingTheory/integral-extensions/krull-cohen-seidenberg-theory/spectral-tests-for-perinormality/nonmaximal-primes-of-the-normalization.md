# Contraction away from the maximal ideal of the base

Let $(R,\mathfrak m)$ be a universally catenary local integral domain with $\dim R\ge 2$. Thus $R$ is Noetherian, and all finitely generated $R$-algebras are catenary. Let $S$ be the integral closure of $R$ in its fraction field. Assume that $R\subsetneq S$ is a minimal ring extension: there is no ring strictly between $R$ and $S$.

Contraction $P\mapsto P\cap R$ gives a bijection from the nonmaximal prime ideals of $S$ to the nonmaximal prime ideals of $R$. For every such $P$, writing $\mathfrak p=P\cap R$, the localizations satisfy

$$
S_P=R_{\mathfrak p}
$$

inside the fraction field of $R$.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md)
- [Normal domain](../normal-domain.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extension.md)
- [Minimal extension of commutative rings](../../minimal-ring-extensions/minimal.md)
- [Maximal ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Extension and contraction of ideals along a ring homomorphism](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Perinormality tested by contraction of prime ideals](contraction-after-localization.md), for the definition of universal catenarity.

## Proof depends on

- [A minimal ring extension is finite or a flat epimorphism](../../minimal-ring-extensions/dichotomy.md), for generation by one element.
- [A finite-type integral commutative algebra over a commutative ring is module-finite](../../integral-algebra-finite.md)
- [Conductor criterion for finite minimal ring extensions](../../minimal-ring-extensions/conductor-trichotomy.md), for maximality of the conductor in $R$, so $\mathfrak m$ is an ideal of both rings.
- [Principal and prime localizations off a common ideal](localizations-off-a-common-ideal.md)
- [Lying over for injective integral ring maps](../lying-over.md)
- [A prime of an integral extension is maximal exactly when its contraction is](../maximality-in-integral-extensions.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)

## Sources

- Neil Epstein and Jay Shapiro, [*Perinormality: a generalization of Krull domains*](https://arxiv.org/pdf/1501.03411v4), arXiv:1501.03411v4 (2015), universal catenarity on p. 8 and the first paragraph of the proof of Corollary 4.8 on pp. 10–11. The proof on p. 11 attributes the common ideal step to Ferrand and Olivier, Theorem 2.2. The [v4 record](https://arxiv.org/abs/1501.03411v4) lists *Journal of Algebra* **451** (2016), 65–84 (checked 19 December 2026).
- Neil Epstein and Jay Shapiro, [*Perinormality: a generalization of Krull domains*](https://doi.org/10.1016/j.jalgebra.2015.12.002), *Journal of Algebra* **451** (2016), 65–84 (not read; unverified).
- Daniel Ferrand and Jean-Pierre Olivier, [*Homomorphismes minimaux d’anneaux*](https://doi.org/10.1016/0021-8693%2870%2990020-7), *Journal of Algebra* **16** (1970), 461–471, Theorem 2.2 (not read; unverified).
