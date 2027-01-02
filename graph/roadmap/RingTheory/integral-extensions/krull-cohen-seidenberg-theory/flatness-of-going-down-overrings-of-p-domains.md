# Flatness of going-down overrings of P-domains

Let $A$ be a commutative integral domain with identity and fraction field $K$. For $a,b\in A$ put

$$
(aA:b)=\{x\in A:xb\in aA\}.
$$

Assume that whenever $P$ is minimal among the prime ideals containing $(aA:b)$ for some $a,b\in A$, the localization $A_P$ is a valuation domain. Such an $A$ is called a *P-domain*.

Let $A\subseteq B\subseteq K$ be an overring satisfying *going-down*: given a prime $Q$ of $B$ and a prime $P'$ of $A$ contained in $Q\cap A$, there is a prime $Q'\subseteq Q$ of $B$ with $Q'\cap A=P'$. Then $B$ is flat as an $A$-module. In other words, $A$ is perinormal. The hypothesis on $B$ is going-down, not integrality.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md) is used here in the commutative case; the overring is taken inside the fraction field of that same domain.
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md) gives the principal ideal $aA$ used to form the colon. The valuation condition on $A_P$ means that divisibility compares any two of its elements in at least one direction.
- [The colon of an ideal by an element](../../noetherian-and-artinian-rings/primary-decomposition/colon-by-an-element.md) gives $(aA:b)$, the case $I=aA$, $x=b$.
- [Prime ideal](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) gives the primes $P$ minimal over $(aA:b)$ and the primes $Q$, $P'$, $Q'$ in going-down.
- [Localization of a module](../../../Algebra/modules/module-localization.md), with $M=A$ and the set $A\setminus P$ inverted, gives $A_P$.
- [Fraction classes of an integral domain form a field](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md) gives the fraction field $K$ containing $B$.
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md) gives the meaning of flatness for the underlying $A$-module $B$.

## Proof depends on

- As recalled by Dumitrescu and Rani (v1, p. 2), the localization of a P-domain at a prime is essential: inside $K$ it is the intersection of its localizations at primes where the local ring is a valuation domain.
- For $P=Q\cap A$, going-down makes the contraction map from the primes of $B_Q$ onto those of $A_P$ surjective, using [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md).
- Theorem 1 (v1, p. 2) says that an overring of an essential domain cannot be proper if every prime of the base has a prime above it, so here $A_P=B_Q$.
- Richman’s local flatness test for overrings, as recalled in the proof of Theorem 2 (v1, p. 2), gives flatness of $B$ over $A$ from these equalities at every prime $Q$ of $B$.

## Expansion

Formalize the P-domain hypothesis using colons by single elements, and derive flatness for overrings satisfying going-down.

## Sources

- Tiberiu Dumitrescu and Anam Rani, *A note on perinormal domains*, *Journal of Commutative Algebra* **10** (2018), no. 3, 305–315. DOI: `10.1216/JCA-2018-10-3-305`. Locators for [arXiv:1511.03832v1](https://arxiv.org/abs/1511.03832v1): overring, going-down and perinormality, p. 1; ring conventions, essential domains, Theorem 1, P-domains and Theorem 2 with proof, p. 2.
- Mathlib, [`Submodule.colon`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Colon.lean#L32-L36), specialized to the ideal $aA$ and the singleton $\{b\}$; [`ValuationRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationRing.lean#L53-L63), for the divisibility formulation of a valuation domain.
