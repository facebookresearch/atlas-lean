# Positive-remainder division of positive integers is unique

For all integers $n > 0$ and $N > 0$, there is a unique pair $(i, m)$ with $i \in \{1, \ldots, N\}$ and $m \in \mathbb Z$ such that $N \cdot m + i = n$.

## Remarks

The source states this in one sentence in the proof of its Theorem 1, asserting that for all $n, N > 0$ there are unique numbers $i$ and $m$ satisfying $[N \cdot m + i = n \wedge n > 0]$ (p. 302). In [the LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md), $i$ indexes the rules for $\mathsf{alpha}$ and $\mathsf{beta}$ over $\{1, \ldots, N\}$ and $m$ is a variable of sort $\mathsf{Int}$ (pp. 301–302). Pinned Mathlib proves a more general form, `existsUnique_sub_zsmul_mem_Ioc` (the additive version of `existsUnique_sub_zpow_mem_Ioc` in `Mathlib/Algebra/Order/Archimedean/Basic.lean`), which states that for $0 < a$ in an Archimedean linearly ordered additive group and any $b, c$, there is a unique $m \in \mathbb Z$ with $b - m \cdot a \in (c, c + a]$; the statement above is phrased for pairs $(i, m)$ over $\mathbb Z$ with the extra hypothesis $n > 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, pp. 301–302.
