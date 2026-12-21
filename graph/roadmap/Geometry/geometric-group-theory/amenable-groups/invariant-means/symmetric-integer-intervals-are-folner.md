# Symmetric integer intervals form a Følner sequence

For $n\in\mathbb N$ let $I_n=\{-n,\ldots,n\}\subseteq\mathbb Z$, with $I_0=\{0\}$. These sets form a right Følner sequence in the additive group of integers. For each $k\in\mathbb Z$ their translation boundary satisfies

$$
\frac{|(I_n+k)\mathbin{\triangle} I_n|}{|I_n|}
=\frac{2\min\{|k|,2n+1\}}{2n+1}
\longrightarrow 0\quad(n\to\infty).
$$

Here $I_n+k=\{x+k:x\in I_n\}$, $\triangle$ denotes symmetric difference and the bars on a set denote cardinality.

## Depends on

- [Right Følner sequences](../folner-sequences/right-folner-sequences.md)

## Proof depends on

- [Symmetric differences and one-sided boundary ratios](../folner-sequences/boundary-ratio-eq-two-mul.md)
- [Enumerating a closed integer interval by translation](../../../../Order/intervals-and-graded-orders/finitary-intervals/enumerating-a-closed-integer-interval-by-transla/enumerating-a-closed-integer-interval-by-transla.md)

## Expansion

Separate the exact boundary count, including disjoint translates, from the limit for a fixed translation.

## Sources

The exact boundary ratio $2\min\{|k|,2n+1\}/(2n+1)$ is derived here.

- Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester 2019 (version of July 30, 2019), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), Example 2.1.13, p. 73, for the Følner property and the limit for each fixed translation.
- ATLAS, [`RightFolner.translate`, `RightFolner.boundaryRatio` and `RightFolner.IsRightFolnerSequence`](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/library/MathlibExt/GroupTheory/RightFolnerSequence.lean#L39-L63), for the definition and right-translation convention.
