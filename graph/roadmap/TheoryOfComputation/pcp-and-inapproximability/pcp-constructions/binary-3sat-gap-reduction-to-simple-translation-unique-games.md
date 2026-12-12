# Binary 3SAT gap reduction to simple translation unique games

For every pair of reals $\varepsilon,\delta$ with $0<\varepsilon<1/2$ and $0<\delta<1/2$, there exists a [bit-coded binary gap reduction](bit-coded-binary-gap-reduction-contract.md) with completeness at least $1-\varepsilon$ and soundness at most $\delta$.

Equivalently, its fixed alphabet is a binary vector space of positive dimension; every output game is finite, nonempty, explicit, unweighted, occurrence-wise simple, and bipartite from side zero to side one; every constraint is a translation in one fixed coordinate system; and one fixed finite-alphabet multi-stack machine computes the output in polynomial time. Satisfiable canonically framed three-slot inputs have a labeling satisfying at least $1-\varepsilon$ of the occurrences, while every unsatisfiable or malformed word has optimum at most $\delta$.

Khot (2002) conjectured that for arbitrarily small positive completeness and soundness errors there is a constant answer size for which distinguishing unique games of value near one from those of small value is NP-hard, and called proving or disproving this an important open problem. Khot, Minzer and Safra (2023) state that the conjecture's correctness remains open and prove the 2-to-2 Games Conjecture with imperfect completeness. The checked Lean development cited below proves the stronger gap-reduction statement on this page; its accompanying preprint is unrefereed.

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- [Bit-coded binary gap-reduction contract for translation unique games](bit-coded-binary-gap-reduction-contract.md)
- [Polynomial bridge from framed CNF words to native three-SAT](framed-cnf-to-native-three-sat.md)
- [Optimum of a unique game](ug-opt.md)

## Proof depends on

Nothing named yet.

## Related topics

- [The Unique Games Conjecture](the-unique-games-conjecture.md)

## Sources

- Checked Lean proof at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`OAI.UniqueGamesTheorem.Theorem.exists_binaryGapReduction` and `OAI.UniqueGamesTheorem.theorem11`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Theorem.lean#L8-L30).
- [Comparator challenge](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L228-L235) and its [configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.json), which permits only `propext`, `Quot.sound`, and `Classical.choice`.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/102.md).
- S. Khot, *On the power of unique 2-prover 1-round games*, Proceedings of the 34th ACM Symposium on Theory of Computing (STOC 2002): abstract; read at <https://dl.acm.org/doi/10.1145/509907.510017>.
- S. Khot, D. Minzer and M. Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, Annals of Mathematics 198 (2023), 1–92: abstract, <https://annals.math.princeton.edu/2023/198-1/p01>; Section 1 read in ECCC TR18-006, revision 2, <https://eccc.weizmann.ac.il/report/2018/006/revision/2/download/>.
- OpenAI, *The Unique Games Theorem* (23 September 2026), [Theorem 1.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Unique-Games-Theorem-September-23-2026/paper.pdf). This is an unrefereed preprint; the checked Lean proof above settles the statement.
