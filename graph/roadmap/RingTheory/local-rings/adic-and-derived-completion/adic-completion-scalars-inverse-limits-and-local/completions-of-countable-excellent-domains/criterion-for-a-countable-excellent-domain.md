# A criterion for realization as the completion of a countable excellent domain

Let $T$ be a commutative Noetherian local ring with identity and maximal ideal $M$. Assume $\mathbb Q\subseteq T$ and that $T$ is complete for the $M$-adic topology.

**Theorem.** There exists a countable excellent local integral domain $(A,\mathfrak m)$ with an isomorphism $T\cong\widehat A$, where $\widehat A=\varprojlim_{n\ge1} A/\mathfrak m^n$, if and only if all three conditions below hold:

1. $T$ is reduced: it has no nonzero nilpotent elements.
2. $T$ is equidimensional: $\dim(T/\mathfrak p)=\dim T$ for each minimal prime $\mathfrak p$ of $T$.
3. The field $T/M$ is countable.

The countability condition on the right concerns the residue field, not the underlying set of $T$. On the left it concerns $A$ itself. Both local rings are Noetherian.

## Depends on

- [Local ring](../../../local-rings-and-residue-fields/local-ring.md) and [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md) specify the convention for local rings here, and [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../../Algebra/rings-and-fields/domain.md) supplies the additional condition on $A$.
- [Adically complete modules](../../adic-completion/adically-complete-module.md) applied to a ring as its own module gives completeness for the powers of its maximal ideal; [Residue field of a local ring](../../../local-rings-and-residue-fields/residue-field-local-ring.md) gives the quotient used in condition 3.
- [The adic completion of a module as compatible residues](../../adic-completion/functoriality-of-adic-completions/completed-module-as-compatible-residues.md), for $A$ as a module over itself and the ideal $\mathfrak m$, gives the completion $\widehat A=\varprojlim_{n\ge1} A/\mathfrak m^n$ in the statement.
- [Nilradical of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md) consists of the nilpotents, so reducedness asks that this ideal vanish.
- In condition 2, minimality is by inclusion among ideals satisfying [Prime ideal of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md); the dimensions of $T$ and its prime quotients are those of [Krull dimension of a commutative semiring](../../../krull-dimension/krull-dimension.md).
- For a Noetherian local ring $A$, Definition 2.6 requires universal catenarity and regular formal fibers after finite residue-field extension: for each prime $P$ of $A$ and every finite extension $L$ of $\kappa(P)=\operatorname{Frac}(A/P)$, the ring $\widehat A\otimes_A L$ is regular, meaning that its localizations at primes satisfy [Regular local ring](../../../regular-local-rings/regular-local-ring.md).
- Universal catenarity requires every [Finitely generated algebra](../../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md) over $A$ to be catenary: between two comparable prime ideals all saturated chains have the same finite length.

## Proof depends on

- In positive dimension, Theorem 3.9 constructs a countable excellent local domain inside $T$ whose maximal-ideal completion gives back $T$ (v1, pp. 10–11).
- In dimension zero, $M$ is the only prime, so [The nilradical of a commutative ring is the intersection of its prime ideals](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical-intersection-of-primes.md) and reducedness give $M=0$; then $T=T/M$ is a countable field and serves as its own excellent domain (v1, p. 12).
- For necessity, Theorem 2.2 gives countability of the residue field (compare [Isomorphism of maximal ideal power quotients of a ring and its completion](../../adic-completion/kernels-of-evaluation-maps-out-of-adic-completio/quotient-maximal-ideal-pow-alg-equiv.md) at $n=1$), and Matsumura’s Theorems 31.7 and 32.2, as used by Loepp and Yu, give equidimensionality of the completion of the universally catenary local domain and reducedness of the completion of the excellent reduced ring, respectively (v1, pp. 2–3, 12).

## Expansion

Formalize the equivalence of Theorem 3.10 with completion taken at the maximal ideal of the countable excellent domain.

## Sources

- S. Loepp and Teresa Yu, [*Completions of countable excellent domains and countable noncatenary domains*](https://doi.org/10.1016/j.jalgebra.2020.09.021), J. Algebra 567 (2021), 210–228. Locators refer to [arXiv:2005.06911v1](https://arxiv.org/abs/2005.06911v1): §2 conventions and Theorem 2.2, pp. 2–3; Definition 2.6, p. 3; Theorem 3.9 and proof, pp. 10–11; Theorem 3.10 and proof, pp. 11–12.
