# Perinormality when the normalization is a minimal extension

Let $(R,\mathfrak m)$ be a universally catenary local integral domain with $\dim R\ge 2$. Thus $R$ is Noetherian, and all finitely generated $R$-algebras are catenary. Let $S$ be the integral closure of $R$ in its fraction field. Assume that $R\subsetneq S$ is a minimal ring extension: there is no ring strictly between $R$ and $S$.

Under these hypotheses, $R$ is perinormal exactly when its normalization $S$ has **more than one maximal ideal**. Here perinormality means that a local overring of $R$ in its fraction field which satisfies going-down must be a localization of $R$ at a prime.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md) and [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md), for the hypotheses on $R$ and the distinction between one and several maximal ideals of $S$.
- [Normal domain](../normal-domain.md) and [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extension.md), for the normalization inside the same field of fractions.
- [Perinormality tested by contraction of prime ideals](contraction-after-localization.md), for the definitions of perinormality, going-down and universal catenarity.

## Proof depends on

- Ferrand–Olivier, Theorem 2.2, as recalled in Epstein–Shapiro’s proof of Corollary 4.8 (v4, p. 11): in this minimal integral extension, the maximal ideal $\mathfrak m$ of $R$ is also an ideal of $S$. Epstein–Shapiro, Corollary 4.5 (p. 9), identifies the localizations at corresponding primes away from that common ideal.
- [A prime of an integral extension is maximal exactly when its contraction is](../maximality-in-integral-extensions.md) and [Going up for integral ring maps](../going-up.md), for contraction of maximal ideals and for the prime order in the local-normalization case. When contraction is bijective for an integral extension, going-up supplies order reflection.
- [Perinormality tested by contraction of prime ideals](contraction-after-localization.md), especially conditions (2) and (3). The proof of Corollary 4.8 uses minimality at $\mathfrak m$ and the normality of the other prime localizations; the dimension assumption puts every height-one prime among those other primes.

## Expansion

Formalize Corollary 4.8 (pp. 10–11) using the contraction tests in Theorem 4.7. Keep the proper minimal extension hypothesis in both directions of the equivalence.

## Sources

- Neil Epstein and Jay Shapiro, [*Perinormality — a generalization of Krull domains*](https://doi.org/10.1016/j.jalgebra.2015.12.002), *Journal of Algebra* **451** (2016), 65–84. Locators refer to [arXiv:1501.03411v4](https://arxiv.org/pdf/1501.03411v4): Definitions 2.1 and 3.1, pp. 2 and 4; Corollary 4.5 and Theorem 4.7, pp. 9–10; Corollary 4.8 and proof, pp. 10–11.
