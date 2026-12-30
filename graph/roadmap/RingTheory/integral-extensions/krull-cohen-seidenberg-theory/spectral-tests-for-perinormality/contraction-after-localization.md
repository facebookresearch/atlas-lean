# Perinormality tested by contraction of prime ideals

Fix an integral domain $R$ and write $K$ for its fraction field. Assume that $R$ is universally catenary: $R$ is Noetherian and every finitely generated $R$-algebra is catenary: saturated chains between the same two primes have the same length.

An *overring* of $R$ is a ring $T$ with $R\subseteq T\subseteq K$. The inclusion satisfies *going-down* if for primes $\mathfrak p\subsetneq\mathfrak q$ of $R$ and a prime $Q$ of $T$ over $\mathfrak q$, there is a prime $P\subseteq Q$ over $\mathfrak p$. The domain $R$ is *perinormal* if every local overring $(T,\mathfrak n)$ satisfying going-down is $R_{\mathfrak n\cap R}$ inside $K$.

The following three conditions are equivalent:

1. $R$ is perinormal.
2. For every prime $\mathfrak p$ of $R$, put $A=R_{\mathfrak p}$. If $A\subseteq S\subseteq K$ and contraction $\operatorname{Spec} S\to\operatorname{Spec} A$ is an order-reflecting bijection, then $S=A$.
3. $R$ satisfies $(R_1)$, and for every prime $\mathfrak p$ of $R$ the following test holds. Write $A=R_{\mathfrak p}$ and let $\overline A$ be its integral closure in $K$. If $A\subseteq S\subseteq\overline A$ and contraction $\operatorname{Spec} S\to\operatorname{Spec} A$ is an order-reflecting bijection, then $S=A$.

The order on each spectrum is inclusion: *order-reflecting* means that $P\cap A\subseteq Q\cap A$ implies $P\subseteq Q$ for primes $P,Q$ of $S$. Condition $(R_1)$ means that $R_{\mathfrak q}$ is a valuation domain for every height-one prime $\mathfrak q$ of $R$.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md) and [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md), for the catenarity convention and the local overrings in the definition.
- [Height of a prime ideal](../../../local-rings/krull-dimension/height-of-prime-ideal.md) and [Normal domain](../normal-domain.md), for height one and integral closure in the fraction field.
- [The going-down property for a ring map](../../going-down-for-flat-maps/going-down-property.md)
- Epstein–Shapiro, pp. 1–2, 4 and 8: going-down, perinormality, condition $(R_1)$ and universal catenarity. The test in (2) does not assume that $S$ is integral over $A$.

## Proof depends on

- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md), for passing perinormality to a prime localization.
- [Discrete valuation rings dominating a one-dimensional local domain](../../../valuation-rings/krull-akizuki-theorem/exists-is-discrete-valuation-ring-domina.md), to test $(R_1)$ at a height-one prime.
- [Equivalent conditions for a Noetherian local domain to be a DVR](../../../valuation-rings/discrete-valuation-rings/dimension-one-characterizations.md), for the localizations at the primes of height one.
- [No subring lies strictly between a DVR and its fraction field](../../../valuation-rings/quotients-and-finite-algebras-of-dvrs/exists-algebra-map-eq-of-mem-subring-of.md), for a localization of the overring over a prime of height one.
- [The normalization under (R₁) is an intersection of discrete valuation rings](normalization-as-an-intersection-of-valuation-rings.md), for the integrality of a local overring with going-down.
- [Going-down rings between a domain and its normalization](going-down-rings-inside-the-normalization.md), for the contraction map of such an overring.

## Sources

- Neil Epstein and Jay Shapiro, [*Perinormality — a generalization of Krull domains*](https://doi.org/10.1016/j.jalgebra.2015.12.002), *Journal of Algebra* **451** (2016), 65–84. Locators refer to [arXiv:1501.03411v4](https://arxiv.org/pdf/1501.03411v4): p. 1 (going-down); Definition 2.1, p. 2; Definition 3.1, p. 4; universal catenarity, p. 8; Theorem 4.7 and proof, pp. 9–10.
