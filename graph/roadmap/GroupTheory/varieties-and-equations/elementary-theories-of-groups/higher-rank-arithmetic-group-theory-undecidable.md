# The first-order theory of a higher rank arithmetic group is undecidable

Let $K$ be a number field, let $S$ be a finite set of places of $K$ containing all archimedean places, and let $A$ be the ring of $S$-integers of $K$. Let $G$ be a connected group scheme over $A$ whose generic fiber $G_K$ is connected, simply connected, and absolutely simple. Assume that $\operatorname{rank}_S G\ge 2$ and that either $G_K$ is isotropic over $K$, or $G=\operatorname{Spin}_q$ for a regular quadratic form $q$ on $A^n$ with $\operatorname{rank}_w G\ge 2$ at some place $w\in S$. If $G=\operatorname{Spin}_q$, assume in addition that $n\ge 9$. Let $\Gamma$ be a centerless congruence subgroup of $G(A)$.

Then the set of first-order sentences in the language of groups that are true in $\Gamma$ is undecidable: no algorithm decides membership in this set on every input sentence.

## Depends on

- [Higher rank arithmetic hypotheses of Avni and Meiri](higher-rank-arithmetic-hypotheses.md)
- [The first-order language of groups](../../../Logic/model-theory/first-order-language-of-groups/group-language.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A definable integer ring on an infinite cyclic subgroup](definable-integer-ring-on-cyclic-subgroup.md)
- [A definable copy of the integer ring implies undecidability](definable-integer-ring-implies-undecidability.md)

## Expansion

The cyclic-subgroup theorem supplies a definable copy of the integer ring in $\Gamma$. Only this direction of interpretation is needed for undecidability. The deduction allows the defining formulas to use parameters without adding names for those parameters to the input language.

## Remarks

The stronger conclusion of Theorem 1.2 is that $\Gamma$ and the ring of integers are bi-interpretable. In contrast, [the elementary theory of a non-abelian free group is decidable](free-group-elementary-theory-decidable-h.md).

## Sources

- N. Avni and C. Meiri, “On the model theory of higher rank arithmetic groups,” *Duke Mathematical Journal* 172 (2023), no. 13, 2537–2590, https://doi.org/10.1215/00127094-2022-0105. Numbering in https://arxiv.org/pdf/2008.01793v2: Setting 1.1, Theorem 1.2, and Corollary 1.4, p. 2; Theorem 5.1, p. 25.
