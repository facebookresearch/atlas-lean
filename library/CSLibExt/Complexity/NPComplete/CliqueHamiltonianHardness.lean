/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CliqueHamiltonianDefs
import CSLibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.Correct
import CSLibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.Reduction

/-!
# CLIQUE reduces to CLIQUE on Hamiltonian graphs

This module proves `cliqueDec_polyManyOneRed_cliqueHamiltonian`: a polynomial-time many-one
reduction from `Cslib.Complexity.Karp.cliqueDec` to `cliqueHamiltonianDec` preserving the decision
on every bit string.

## Construction and relation to the source

Given a valid `cliqueDec` encoding of `(k, G)` on `n` vertices with `k ≤ n`, the reduction
(`Internal.Correct.cliqueToHam`) produces the `GraphColoringInstance` encoding of the join
`G ∨ K_{n+3}` on `2 * n + 3` vertices with clique threshold `k + n + 3`. Every vertex of the added
clique `K_{n+3}` is adjacent to all other vertices, so interleaving the `n` original vertices with
`n` vertices of `K_{n+3}` and closing through the remaining three vertices gives a Hamiltonian cycle
on `2 * n + 3 ≥ 3` vertices for every `n : ℕ`, and cliques of size at least `k + n + 3` in
`G ∨ K_{n+3}` correspond to cliques of size `k` in `G`. Malformed bit strings and instances with
`k > n` are sent to the empty bit string, which does not decode and is rejected.

The two combinatorial ingredients of the join construction appear in Cavallaro (2019), using the
graph join ("product graph `G * H`", Definition 5.17, p. 59): Lemma 6.7 (p. 65) gives the
clique-threshold shift under joining with a complete graph (`ω(G) ≥ k ↔ ω(G * K_3) ≥ k + 3`
for `k ≥ 3`), and Lemma 7.6 (p. 69) gives the alternating Hamiltonian cycle in `G * K_{n_G}`.
Extending this to `K_{n+3}` and every `k`, padding the complete graph to `K_{n+3}` (so
`2 * n + 3 ≥ 3` and the reduction handles every `n : ℕ` and `k ≤ n`
uniformly, including `n < 3` and `k ≤ 3`) and the bitstring Turing-machine implementation are
derived here. By contrast, Cavallaro's Theorem 6.2 (p. 64) uses a different construction: the
Hamiltonian closure of Definition 4.2 (p. 40) together with Lemma 4.3 (p. 41) and Lemma 6.3
(p. 64); the chapter introduction on p. 63 assumes `ω(G) > 3` without loss of generality by noting
that small cliques can be checked in polynomial time by brute force, rather than giving an explicit
branch inside the proof of Theorem 6.2.

The polynomial-time Turing machine (`Internal.Reduction.isPolyTime_cliqueToHam`) reuses
`CliquePrepare`, `CliqueWalk`, `EmitEdge` and `edgesOfBits` from
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal`, `UnaryNat`, `Copy` and `Frame`
from `CSLibExt.Computability.Complexity.PolynomialEncoding`, and
`CSLibExt.Computability.Complexity.Host`, and adapts the `edgesOfBits` helper lemmas,
`bitEncode_list_append`, and machine-wiring helpers (`walkSlot`, `embed_num`, `assemble_edges`,
`encodeList_bound`, `mem_parse`) from
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness`.

## References

- [D. Cavallaro, *Hamiltonicity and the computational complexity of graph problems* (Definition 4.2,
  p. 40; Lemma 4.3, p. 41; Definition 5.17, p. 59; Chapter 6 introduction, p. 63; Theorem 6.2 and
  Lemma 6.3, p. 64; Lemma 6.7, p. 65; Lemma 7.6, p. 69)][cavallaro2019hamiltonicity]
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE (not read; unverified)
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "hamiltonian"
  (`gc_1092`), problem Clique (not read; unverified)
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian

/-- **CLIQUE reduces to CLIQUE on Hamiltonian graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Cavallaro (2019), Theorem 6.2; Garey and Johnson (1979),
[GT19] (parent problem). -/
public theorem cliqueDec_polyManyOneRed_cliqueHamiltonian :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.cliqueDec cliqueHamiltonianDec :=
  ⟨Internal.Correct.cliqueToHam, Internal.Reduction.isPolyTime_cliqueToHam,
    Internal.Correct.cliqueDec_eq_cliqueHamiltonianDec⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian
