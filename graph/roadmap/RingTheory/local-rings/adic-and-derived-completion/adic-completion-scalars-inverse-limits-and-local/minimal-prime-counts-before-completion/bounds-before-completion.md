# Bounds on minimal prime counts before completion in equal characteristic zero

Let $(T,\mathfrak m)$ be a commutative Noetherian local ring containing $\mathbb Q$ and complete for the powers of $\mathfrak m$. Fix an integer $k\ge 1$. Write $\operatorname{Min}(T)$ for the primes minimal under inclusion in $T$. Use the following three counts (Definition 1.3):

- $N=|\operatorname{Min}(T)|$ counts all minimal primes separately.
- For $d_2$, partition $\operatorname{Min}(T)$ by the integer $\dim(T/\mathfrak p)$ and count the blocks.
- For $d_1$, put each $\mathfrak p$ for which $T_{\mathfrak p}$ is not a field in a singleton block; among the remaining primes use one block for each value of $\dim(T/\mathfrak p)$. Count the blocks in this partition.

Consider a countable excellent Noetherian local ring $(A,\mathfrak n)$ with $|\operatorname{Min}(A)|=k$ and an isomorphism $\widehat A\cong T$, where $\widehat A$ is the $\mathfrak n$-adic completion. **Baily–Loepp, Theorem 1.4**, gives two implications:

1. **Sufficient:** If $T/\mathfrak m$ is countable and $d_1\le k\le N$, then such an $A$ exists.
2. **Necessary:** If such an $A$ exists, then $T/\mathfrak m$ is countable and $d_2\le k\le N$.

Countability of $A$ refers to the whole ring, whereas countability on the $T$ side refers only to its residue field. The two lower bounds need not agree; the necessary condition is not asserted to suffice in general.

## Depends on

- [Local ring](../../../local-rings-and-residue-fields/local-ring.md) and [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md) give the ring conventions. The countability condition on $T$ uses the [Residue field of a local ring](../../../local-rings-and-residue-fields/residue-field-local-ring.md).
- [The adic completion of a module as compatible residues](../../adic-completion/functoriality-of-adic-completions/completed-module-as-compatible-residues.md) gives $\widehat A$, applied to $A$ as a module over itself with the ideal $\mathfrak n$. [Adically complete modules](../../adic-completion/adically-complete-module.md), for $T$ over itself with its maximal ideal, gives the completeness of $T$.
- Minimality is among the ideals satisfying [Prime ideal of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md). The component dimensions use [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) and [Krull dimension of a commutative semiring](../../../krull-dimension/krull-dimension.md).
- In the test for $d_1$, invert the elements outside $\mathfrak p$ as in [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md); the resulting ring must be a [Field](../../../../../Algebra/rings-and-fields/field.md) for the prime to be grouped with another.
- Under Definitions 2.1–2.3, excellence of $A$ requires universal catenarity and geometric regularity of its formal fibers: for every prime $P$ of $A$ and finite extension $L/\kappa(P)$, all local rings of $\widehat A\otimes_A L$ must be regular in the sense of [Regular local ring](../../../regular-local-rings/regular-local-ring.md).

## Proof depends on

- Corollary 4.14 handles dimension zero with $A=T$ and in positive dimension chooses $k$ blocks, leaving every singular minimal prime alone and keeping the quotient dimension constant in each block, then applies Proposition 4.13 to realize the blocks by contraction.
- Proposition 4.15 uses [Completion of a Noetherian local ring is faithfully flat](../../adic-completion/kernels-of-evaluation-maps-out-of-adic-completio/faithfully-flat-adic-completion-maximal.md) to lift minimal primes, universal catenarity to make the components above each minimal prime of $A$ equidimensional, and the residue-field isomorphism to pass countability to $T/\mathfrak m$.

## Expansion

This node covers Theorem 1.4 of Baily–Loepp and follows its arXiv v1 text. A good expansion first adds the missing prerequisites as pages: excellent local rings, with formal fibers and their geometric regularity (now described only inside the last `## Depends on` item) and universally catenary rings, which have no page. For the proof it needs the construction behind Proposition 4.13 (the intersection-preserving subrings of Sections 3–4) and the formal-catenarity step used in Proposition 4.15, then the two implications as separate pages.

## Related results

- [A criterion for realization as the completion of a countable excellent domain](https://github.com/facebookresearch/atlas-lean/blob/e41c4388b04bcf4983f8ad914f26b398f7889303/graph/roadmap/RingTheory/local-rings/adic-completion-scalars-inverse-limits-and-local/completions-of-countable-excellent-domains/criterion-for-a-countable-excellent-domain.md) treats the domain case; the two bounds here concern a prescribed number of minimal primes and do not require $T$ to be reduced.
- [Building a ring map from its adic reductions](https://github.com/facebookresearch/atlas-lean/blob/23346e618c1ac18f8eb96a9d5bb1825099baec91/graph/roadmap/RingTheory/local-rings/adic-completion-scalars-inverse-limits-and-local/ring-maps-from-compatible-adic-reductions/ring-map-from-all-levels.md) constructs maps from compatible quotient maps rather than counting minimal primes before completion.

## Sources

- B. Baily and S. Loepp, *Completions of countable excellent local rings in equal characteristic zero*, *Journal of Algebra and Its Applications* **23** (2024), no. 11, article 2450191. DOI: `10.1142/S0219498824501913`; Zbl 1554.13008. Locators for [arXiv:2208.04934v1](https://arxiv.org/abs/2208.04934v1): Definition 1.3 and Theorem 1.4, p. 2; local-ring conventions and Definitions 2.1–2.3, pp. 2–3; Definition 4.1, p. 6; Proposition 4.13 and Corollary 4.14, pp. 11–13; Proposition 4.15 and the concluding proof of Theorem 1.4, p. 13.
