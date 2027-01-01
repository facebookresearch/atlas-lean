# One Artin–Rees index for all ideals

Suppose $A$ is a commutative Noetherian ring with identity satisfying the $J$-2 condition: for each finite-type $A$-algebra $B$, the primes $\mathfrak p$ for which $B_{\mathfrak p}$ is regular form an open subset of $\operatorname{Spec}(B)$. Fix an inclusion $N\subseteq M$ of finitely generated $A$-modules and assume $\dim\operatorname{Supp}_A(M/N)\le 1$.

There is a positive integer $s$, depending only on the pair $N\subseteq M$, such that for every ideal $I$ of $A$ and every integer $n\ge s$ one has the equality of submodules of $M$

$$
I^nM\cap N=I^{n-s}\bigl(I^sM\cap N\bigr).
$$

Thus the index is chosen before the ideal. The dimension bound is on the support of the quotient, not on the ambient ring.

## Depends on

- In a [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md), the $J$-2 hypothesis tests every [Finitely generated algebra](../../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md) over the ring; the relevant point of its spectrum is regular when its localization is a [Regular local ring](../../../regular-local-rings/regular-local-ring.md).
- The [Finitely generated module](../../../../modules/finitely-generated-module.md) hypothesis applies to both $N$ and $M$. For the [Quotient module](../../../../../Algebra/modules/quotient-module.md) $Q=M/N$, the [Support of a module](../../../../modules/module-support.md) consists of the primes at which $Q$ has nonzero localization; the dimension bound counts lengths of chains of primes in this support, as in [Krull dimension of a commutative semiring](../../../krull-dimension/krull-dimension.md) for $A/\operatorname{Ann}_A(Q)$.
- In [Ideal filtrations and the adic filtration](ideal-filtration.md), the $n$th term is $I^nM$ for the adic filtration; intersecting this term with $N$ takes place inside $M$, and $I^0=A$.
- $N$ is a [Submodule](../../../../../Algebra/modules/submodule.md) of $M$, and the conclusion is an equality of submodules of $M$; it holds for every [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md) $I$ of $A$. In the $J$-2 condition, $\mathfrak p$ runs over the [Prime ideals](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) of $B$, and $B_{\mathfrak p}$ is the [Localization of a module](../../../../../Algebra/modules/module-localization.md) of $B$, as a module over itself, at $S=B\setminus\mathfrak p$.

## Proof depends on

- With $Q=M/N$, reduction modulo $J=\operatorname{Ann}_A(Q)$ preserves its global relation type; the [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) $A/J$ has dimension at most one because $\operatorname{Supp}_A Q=V(J)$ for this finite module (`Module.support_eq_zeroLocus`; pp. 7 and 13).
- Theorem 3 bounds the global relation type of $Q$ over $A/J$: for every adic filtration of $Q$, the effective relations of its Rees module vanish above a common degree (see [The Rees module of an ideal filtration](rees-module.md); Definition 2.4, p. 5; Theorem 3, pp. 2, 12–13).
- Theorem 2 bounds the strong uniform Artin–Rees number of $N\subseteq M$ by the global relation type of $Q$, so that one index works for all ideals (pp. 2 and 7).

## Related results

- [Artin–Rees lemma for modules over a commutative Noetherian ring](../../artin-rees-lemma.md) fixes the ideal first; the index supplied there may depend on it.

## Expansion

Formalize Theorem 1 with the existential index outside both universal quantifiers.

## Sources

- Francesc Planas-Vilanova, [*The strong uniform Artin-Rees property in codimension one*](https://doi.org/10.1515/crll.2000.081), *Journal für die reine und angewandte Mathematik* **527** (2000), 185–201. Locators for [arXiv:math/9902106v1](https://arxiv.org/abs/math/9902106v1): Theorem 1 and the ordinary and uniform indices, p. 1; Theorems 2–3, p. 2; ring and dimension conventions, p. 3; Definition 3.1 and Theorem 2, p. 7; proof of Theorem 3, pp. 12–13; proof of Theorem 1, p. 13.
