# Binary 3SAT gap reduction to simple translation unique games, as a statement

This is the statement that for each pair of reals $0<\varepsilon,\delta<1/2$, there exist a dimension $s\ge1$, an alphabet $[q]$ with $q\ge2$ identified by a fixed bijection with $\mathbb F_2^s$ (hence $q=2^s$), and a deterministic machine with finite control and finitely many finite-alphabet stacks. On every raw binary word it computes the explicit output in polynomial time in the input bit length. The output has a finite vertex set and a nonempty list of unweighted constraints, with a bipartition so each constraint goes from side zero to side one and no two occurrences have the same endpoints. A constraint has forward and inverse permutation tables, with forward map $z\mapsto z+b_e$ in the fixed coordinates. The serialized output gives the vertex count, alphabet size, and number of constraints followed by endpoints and forward tables, all as unary self-delimiting naturals.

For a satisfiable canonically encoded three-slot CNF, some vertex labeling satisfies at least the fraction $1-\varepsilon$ of the constraints; for every other word, every labeling satisfies at most the fraction $\delta$. A directed constraint is satisfied if its map sends the source label to the target label. Variable names in the input are binary naturals, least-significant digit first, framed by leading $1$s per digit and a final $0$; each signed literal consists of the sign bit, $1$ for a positive literal, followed by its framed name. The clause list uses a leading $1$ for each clause and a final $0$, with no trailing bits. The dimension, identification, machine and time polynomial are independent of the input.

Khot (2002) conjectured that for arbitrarily small $\zeta,\delta>0$ there is a constant $k(\zeta,\delta)$ such that it is NP-hard to determine whether a unique 2-prover game with answers from a domain of size $k$ has value at least $1-\zeta$ or at most $\delta$, and called it "an important open problem to prove (or disprove)" the conjecture; Khot, Minzer and Safra (2023) write that "the correctness of the conjecture itself remains open", and prove the 2-to-2 Games Conjecture "(albeit with imperfect completeness)". A proof of the statement here has been claimed in an OpenAI preprint, "The Unique Games Theorem" (23 September 2026).

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- The nonempty simple bipartite translation game and finite-alphabet machine reduction on framed three-slot inputs defined above.
- [Finite-alphabet TM2 with binary input and output](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Expansion

Introduce a bit-coded reduction to finite nonempty games and a translation-only subtype. Isolate the tests for occurrence-wise simplicity, zero/one sides, and the per-edge affine translation law. Give a bridge from the framed three-slot input code to the native SAT language before drawing consequences for standard formulations.

## Related topics

- [The Unique Games Conjecture](the-unique-games-conjecture.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.UniqueGamesTheorem.theorem11` in the challenge file [lean/ComparatorChallenges/UniqueGamesTheorem.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L5-L235), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/102.md)
- S. Khot, *On the power of unique 2-prover 1-round games*, Proceedings of the 34th ACM Symposium on Theory of Computing (STOC 2002): abstract; read at <https://dl.acm.org/doi/10.1145/509907.510017>.
- S. Khot, D. Minzer and M. Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, Annals of Mathematics 198 (2023), 1–92: abstract, <https://annals.math.princeton.edu/2023/198-1/p01>; Section 1 read in ECCC TR18-006, revision 2, <https://eccc.weizmann.ac.il/report/2018/006/revision/2/download/>.
- OpenAI, *The Unique Games Theorem* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Unique-Games-Theorem-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
