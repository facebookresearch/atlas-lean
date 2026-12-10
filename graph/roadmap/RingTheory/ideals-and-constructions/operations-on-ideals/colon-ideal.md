# Colon of two ideals

As in the Stacks Project's conventions (Section 10.2, Tag 00AQ), rings are commutative with $1$, and the zero ring is allowed.

Let $R$ be a ring and $I$ an [ideal](../../commutative-rings/ideal.md) of $R$. For an element $a \in R$, the *colon* $(I : a)$ is the set of the $x \in R$ with $xa \in I$. More generally, for an ideal $J$ of $R$, the colon $(I : J)$ is the set of the $x \in R$ with $xJ \subseteq I$, that is, with $xy \in I$ for every $y \in J$.

## Remarks

Mathlib defines the colon more generally for a submodule $N$ of a module $M$ and a subset $S$ of $M$, as the ideal of scalars $r$ with $rs \in N$ for every $s \in S$: [Submodule.colon](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Colon.lean#L34 "Submodule.colon").

## Depends on

- [Ideal of a ring](../../commutative-rings/ideal.md)

## Sources

- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (Commutative Algebra chapter compiled 14 July 2026), Section 10.28 (A meta-observation about prime ideals, Tag 05K7), https://stacks.math.columbia.edu/tag/05K7, the paragraph before Lemma 10.28.1, which defines $(I : a)$ and $(I : J)$.
