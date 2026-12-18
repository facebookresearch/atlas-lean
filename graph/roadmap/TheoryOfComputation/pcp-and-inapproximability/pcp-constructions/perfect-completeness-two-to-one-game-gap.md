# Perfect-completeness gap for two-to-one projection games, as a statement

This is the statement that for each rational $0<\delta<1$ there is one deterministic polynomial-time finite-stack machine with finite stack alphabets, and a fixed integer $q\ge 2$. On every raw input word the machine outputs a finite bipartite game with a nonempty list of unweighted edge occurrences. Left labels form $[2q]$ and right labels $[q]$; each edge has a projection $[2q]\to[q]$ with exactly two preimages per image label. An edge is satisfied when the projection of the chosen left label equals the right label. The game value is the maximum satisfied fraction over all labelings, with multiplicity in the edge list. On a satisfiable binary 3CNF input the value is exactly $1$; on every other word it is at most the real cast of $\delta$.

Input decoding uses a list of three-slot clauses, a sign bit for each literal, $1$ for a positive literal, and canonically framed binary variable names, least-significant digit first, stopping at the list terminator and rejecting any trailing bits. The output consists of the two vertex counts, $q$, the edge count and, for each edge, both endpoints and its full projection table, written as unary self-delimiting naturals. The polynomial time bound is in the original input bit length; $q$ is fixed before that input is read.

Khot (2002) proposed the $d$-to-$1$ Games Conjecture, whose YES case asks for a coloring satisfying all the constraints, as Dinur, Khot, Kindler, Minzer and Safra (2025) state it; they write that their reduction "led to the proof of Conjecture 1.5 with imperfect completeness and $d = 2$", the variant in which a coloring need only satisfy a $1-\delta$ fraction of the constraints, and Khot, Minzer and Safra (2023) completed the proof of the 2-to-2 Games Conjecture "(albeit with imperfect completeness)". A proof of the statement here has been claimed in an OpenAI preprint, "Perfect completeness for 2-to-1 games" (23 September 2026).

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- The exact two-to-one projection game, value and coded-input reduction model above.
- [Finite-alphabet TM2 with binary input and output](../../models-of-computation-and-computability/turing-machines/multi-tape-turing-machines/finite-alphabet-tm2-binary-abi.md)

## Expansion

Separate projections and game value from the gap-preserving construction; prove correctness for the raw bit language, including its malformed no-instances. Do not infer a simple-graph condition, use a real rather than rational input error, or replace value $1$ by a limit as the error tends to zero.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.PerfectCompleteness.Theorem11.exists_reduction` in the challenge file [lean/ComparatorChallenges/PerfectCompleteness.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PerfectCompleteness.lean#L5-L181), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PerfectCompleteness.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/105.md)
- I. Dinur, S. Khot, G. Kindler, D. Minzer and M. Safra, *Towards a proof of the 2-to-1 games conjecture?*, Theory of Computing 21 (2025), Article 11, 1–50: Section 1.1, <https://theoryofcomputing.org/articles/v021a011/>.
- S. Khot, D. Minzer and M. Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, Annals of Mathematics 198 (2023), 1–92: abstract, <https://annals.math.princeton.edu/2023/198-1/p01>; Section 1 read in ECCC TR18-006, revision 2, <https://eccc.weizmann.ac.il/report/2018/006/revision/2/download/>.
- OpenAI, *Perfect completeness for 2-to-1 games* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Perfect-completeness-for-2-to-1-games-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
