# A positive finite count of ideal vertices

Let $R$ be a commutative ring with identity and let $n$ be an integer with $n\ge 1$. The annihilating-ideal graph $\mathbb{AG}(R)$ has exactly $n$ vertices if and only if $R$ has exactly $n$ nonzero proper ideals. Here a vertex is a nonzero ideal $I$ such that $IJ=(0)$ for some nonzero ideal $J$ of $R$, and the nonzero proper ideals are those satisfying $(0)\subsetneq I\subsetneq R$.

## Depends on

- [The graph of ideals with nonzero annihilator](ideal-vertices.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [A finite nonempty ideal vertex set forces Artinianness](artinian-from-finite-nonempty-vertices.md)
- [The ideal vertices of an Artinian ring](artinian-ideal-vertices.md)
- [Finiteness of the nonzero proper ideals makes each a vertex](vertices-from-finitely-many-proper-ideals.md)

## Proof

Every vertex is a nonzero proper ideal: the whole ring cannot annihilate a nonzero ideal $J$, since $RJ=J$. If there are exactly $n$ vertices, their set is finite and nonempty, so $R$ is Artinian. In an Artinian ring every nonzero proper ideal is a vertex, giving the same count. Conversely, if there are exactly $n$ nonzero proper ideals, their set is finite, so each is a vertex. The two sets then coincide and the graph has exactly $n$ vertices.

## Remarks

The positivity hypothesis matters: an integral domain that is not a field has no ideal vertices, but any nonzero nonunit generates a nonzero proper ideal. The cited version is the arXiv preprint.

## Sources

- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/pdf/0808.3187v2), arXiv:0808.3187v2 (2011), §1, final assertion of Theorem 1.4 and its proof, p. 5.
