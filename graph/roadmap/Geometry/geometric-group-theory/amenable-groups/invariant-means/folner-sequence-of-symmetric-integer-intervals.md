# Symmetric integer intervals form a Følner sequence

For $n\in\mathbb N$ let $I_n=\{-n,\ldots,n\}\subseteq\mathbb Z$, including $I_0=\{0\}$. These finite nonempty sets form a right Følner sequence in the additive group of integers. For every fixed $k\in\mathbb Z$,

$$
\lim_{n\to\infty}\frac{|(I_n+k)\mathbin{\triangle} I_n|}{|I_n|}=0.
$$

Here $I_n+k=\{x+k:x\in I_n\}$, $\triangle$ denotes symmetric difference and the bars on a set denote cardinality.

## Depends on

- [Right Følner sequences](../folner-sequences/right-folner-sequences.md)

## Proof depends on

- [Translation boundary of a symmetric integer interval](integer-interval-translation-boundary.md)
- [A constant divided by the index tends to zero](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-const-div-at-top-nhds-zero-nat.md), along the odd indices $2n+1$.

## Sources

- Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester 2019 (version of July 30, 2019), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), Example 2.1.13, p. 73, for the Følner property and the limit for each fixed translation (not read; unverified).
- ATLAS, [RightFolner.translate, RightFolner.boundaryRatio and RightFolner.IsRightFolnerSequence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/library/MathlibExt/GroupTheory/RightFolnerSequence.lean#L39-L63), for the definition and right-translation convention.
