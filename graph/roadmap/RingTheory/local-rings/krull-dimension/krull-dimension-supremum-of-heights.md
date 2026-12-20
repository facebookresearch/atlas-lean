# The Krull dimension of a ring is the supremum of the heights of its prime ideals

Let $R$ be a commutative ring with identity. Then the Krull dimension of $R$ equals the supremum of the heights $\operatorname{ht}(\mathfrak p)$ of the prime ideals $\mathfrak p$ of $R$, and it also equals the supremum of the heights $\operatorname{ht}(\mathfrak m)$ of the maximal ideals $\mathfrak m$ of $R$:

$$
\dim R = \sup_{\mathfrak p \text{ prime}} \operatorname{ht}(\mathfrak p) = \sup_{\mathfrak m \text{ maximal}} \operatorname{ht}(\mathfrak m).
$$

The suprema are taken in $\{-\infty, 0, 1, 2, \dots\} \cup \{\infty\}$, where the Krull dimension also lives, so that the supremum of the empty set is $-\infty$; the zero ring has no prime ideals and dimension $-\infty$.

## Depends on

- [Krull dimension of a commutative semiring](krull-dimension.md)
- [Height of a prime ideal](height-of-prime-ideal.md)

## Proof depends on

- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../height-equals-dimension-localization.md)

## Remarks

- For nonzero $R$, Gathmann, Remark 11.5 (c), gives the supremum over maximal ideals both as $\sup_{\mathfrak m} \dim R_{\mathfrak m}$ and as $\sup_{\mathfrak m} \operatorname{codim} \mathfrak m$. The convention for the empty spectrum is not given there.
- Mathlib states both equalities for nontrivial commutative rings, the zero ring excluded: [Ideal.sup_isPrime_height_eq_ringKrullDim](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Height.lean#L449 "Ideal.sup_isPrime_height_eq_ringKrullDim") and [Ideal.sup_isMaximal_height_eq_ringKrullDim](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Height.lean#L464 "Ideal.sup_isMaximal_height_eq_ringKrullDim").

## Sources

- The Stacks Project, version 58aa526, Section 10.60 (Dimension), Lemma 10.60.4, <https://stacks.math.columbia.edu/tag/00KG>, with Definition 10.60.2, <https://stacks.math.columbia.edu/tag/00KE>, and Topology, Definition 5.10.1, <https://stacks.math.columbia.edu/tag/0055>, for the values of the dimension and the value $-\infty$ for an empty spectrum.
- Andreas Gathmann, *Commutative Algebra*, class notes, TU Kaiserslautern, 2013/14, https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf, Chapter 11 (Dimension), Remark 11.5 (c).
