# Grid norms and grid regularity of Boolean matrices (Kelley–Lovett–Meka)

The [grid average](grid-average.md) samples rows and columns uniformly with replacement and
averages the product of the entries in the resulting grid. The [grid norm](grid-norm.md)
takes a root of that average. For a Boolean matrix on two nonempty finite sets and positive
integer grid dimensions $k,\ell$, let $\delta$ be the [fraction of entries equal to one](density.md).
Then [the density is at most the grid norm](grid-norm-ge-density.md). Under
[grid regularity](is-grid-regular.md) with tolerance $\varepsilon$, the grid norm is at most
$(1+\varepsilon)\delta$. This comparison measures pseudorandomness without requiring every
rectangle to have the same density.

[Regular matrices have uniform products](grid-regular-product-uniform.md) gives the
quantitative product estimate, with its nonzero, moment-order, and row lower-bound
hypotheses. The [grid-regularity decomposition](afklm-grid-regularity-decomposition.md)
uses the notion for Boolean matrix multiplication. The connection with the spreadness
method in the [Kelley–Meka bound for three-term progressions](../../../Combinatorics/additive-combinatorics/progressions-dense-sets/roth-numbers-and-three-term-progressions/bounds-for-roth-numbers/roth-number-log-power-decay-holds.md)
is discussed in Kelley–Lovett–Meka, §4.2.

## Sources

- Z. Kelley, S. Lovett and R. Meka, [Explicit separations between randomized and deterministic Number-on-Forehead communication](https://arxiv.org/abs/2308.12451v2), ECCC TR23-124, §§4.1–4.2, Definition 4.1, Claim 4.2, and Lemma 4.8.
- A. Abboud, N. Fischer, Z. Kelley, S. Lovett and R. Meka, [New Graph Decompositions and Combinatorial Boolean Matrix Multiplication Algorithms](https://arxiv.org/abs/2311.09095v2), STOC 2024, §§2.3–2.4 and Theorem 3.1.
