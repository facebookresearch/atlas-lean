# Levin reductions (witness-preserving many-one reductions)

A Levin reduction maps instances and translates witnesses in both directions: it sends a witness for the original instance to one for its image and pulls back **any** witness for the image.

Let $B=\{0,1\}^*$ be the set of finite bitstrings, including the empty string, and let $R_1,R_2\subseteq B\times B$ be relations. A triple of functions $f:B\to B$ and $g,h:B\times B\to B$ is a **Levin reduction** from $R_1$ to $R_2$ exactly when all three functions are [polynomial-time computable](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md) under the canonical bitstring encodings (including the encoding of pairs) and, for every $x,w\in B$,

- if $(x,w)\in R_1$, then $(f(x),g(x,w))\in R_2$, and
- if $(f(x),w)\in R_2$, then $(x,h(x,w))\in R_1$.

## Related results and definitions

See [why the instance map is a Karp reduction](is-karp-reduction.md), [honesty](is-honest.md) and [NP-hardness under Levin reductions](levin-nphard.md). For promise problems, see the [deterministic](is-promise-levin-reduction.md) and [randomized](is-randomized-levin-reduction.md) variants.

## Sources

- Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia", *39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024, https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Definitions 7, 9 and 10, Remark 8).
