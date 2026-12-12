# Graph isomorphism in ZPP with an MKTP oracle

Given the adjacency matrices of two simple undirected graphs on $n$ labeled vertices, decide whether a permutation of the vertices takes one graph to the other. This decision problem belongs to $\mathrm{ZPP}^{\mathrm{MKTP}}$: with an oracle deciding whether a string has KT complexity at most a given threshold, a randomized algorithm answers correctly in expected polynomial time.

## Proof idea

Section 5 applies the group criterion with $H=S_n$, of order $n!$. A labeled graph is represented uniquely by its adjacency matrix, and a permutation by its function table. The invariant in each case is the identity; the object invariant is not an isomorphism test.

The direct proof in §3 chooses independent fair bits $r_i$ and uniform permutations $\pi_i$ and concatenates the adjacency matrices of $\pi_i(G_{r_i})$. For nonisomorphic graphs with equal orbit size $2^s$, each sample carries $s+1$ bits of entropy: its orbit identifies the bit. For isomorphic graphs there is only one orbit. On rigid graphs, the Lehmer code indexes the permutations, and blocking several indices amortizes the rounding cost. On nonrigid graphs the proof indexes cosets of the automorphism group instead. A one-sided estimate of the orbit size sets the KT threshold so that no isomorphic input is rejected. The direct proof obtains the other error direction by search-to-decision for graphs; the generic no-false-positive reduction uses circuit inversion instead.

## Depends on

- [Isomorphism of graph codes](../../../fine-grained-complexity/graph-isomorphism-in-quasipolynomial-time/isomorphic.md)
- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)

## Proof depends on

- [Group criteria for zero-error isomorphism with an MKTP oracle](group-criteria-for-zpp-with-mktp.md)

## Informally uses

- [Orbit–stabilizer formula: the length of an orbit is the index of a stabilizer](../../../../GroupTheory/permutation-groups/group-actions/orbit-stabilizer-formula.md)
- [Permutation subgroup routines for canonical generators](isomorphism-proof-tools/permutation-subgroup-algorithms.md)
- [Counting and block encoding for KT estimates](isomorphism-proof-tools/counting-and-block-encoding-for-kt.md)

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, Theorem 3.1, §§1 and 3.1–3.4, and the application following Theorem 5.7 (Theorem 1 in [arXiv v1](https://arxiv.org/abs/1710.09806v1)).
