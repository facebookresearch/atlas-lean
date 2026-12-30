# Strict vertex cover density gaps from binary 3SAT, as a statement

This is the statement that for every integer $m\ge4$ there is one deterministic polynomial-time finite-stack machine with finite stack alphabets that maps every raw binary word $x$ to an explicit finite simple unweighted graph $G_x$. Edges are a list of distinct increasing endpoint pairs. The bit output is the framed binary vertex count, all vertex names, the edge count and all edge endpoints. Let $\tau(G)$ be the minimum cardinality of a vertex set meeting every edge, and let $n=|V(G_x)|$. On a satisfiable canonically encoded three-slot CNF the graph satisfies $\tau(G_x)<(1/2+1/m)n$; on every other word, including malformed encodings, $\tau(G_x)>(1-1/m)n$. Both inequalities are strict and are between real numbers after casting the natural cardinalities.

Input clauses have three signed literals with canonically framed little-endian binary natural variable names (a leading $1$ per digit and a closing $0$); each signed literal consists of the sign bit, $1$ for a positive literal, followed by its framed name; a leading $1$ introduces each clause and $0$ ends the clause list. Decoding requires exhaustion of the input. The time bound is polynomial in the original input bit length for fixed $m$.

Khot and Regev (2008) showed, based on Khot's Unique Games Conjecture, that vertex cover is hard to approximate within any constant factor better than $2$; Khot, Minzer and Safra (2023) state, as an implication of their 2-to-2 Games Theorem, that Vertex Cover is NP-hard to approximate within a factor strictly less than $\sqrt2$. A proof of the statement here has been claimed in an OpenAI preprint, "The Factor-Two Hardness Threshold for Vertex Cover" (23 September 2026).

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- The cover predicate, minimum cover cardinality and explicit bit serialization above.
- [Finite-alphabet TM2 with binary input and output](../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Expansion

The [independent-set density gap from the 2-to-2 Games Theorem](two-to-two-games-and-grassmann-tests/vertex-cover-sqrt2.md) records the thresholds behind the weaker vertex-cover benchmark, not a proof of the strict binary-3SAT reduction. For that reduction, separate preservation of coverage and the minimum cover size under graph encoding from the proof of the strict bounds on satisfiable, unsatisfiable, and malformed inputs. Keep the vertex count explicit even for edgeless graphs: neither strict inequality can hold when the output has zero vertices. The [sub-two approximation consequence](vertex-cover-factor-below-two-decides-sat.md) is treated separately.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.VertexCover.explicit_cover_gap` in the challenge file [lean/ComparatorChallenges/VertexCover.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VertexCover.lean#L5-L146), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VertexCover.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/102.md)
- S. Khot and O. Regev, *Vertex cover might be hard to approximate to within $2-\varepsilon$*, Journal of Computer and System Sciences (2008): abstract; read in the authors' copy, <https://cs.nyu.edu/~khot/papers/vc_hard.pdf>.
- S. Khot, D. Minzer and M. Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, Annals of Mathematics 198 (2023), 1–92: abstract, <https://annals.math.princeton.edu/2023/198-1/p01>; Section 1 read in ECCC TR18-006, revision 2, <https://eccc.weizmann.ac.il/report/2018/006/revision/2/download/>.
- OpenAI, *The Factor-Two Hardness Threshold for Vertex Cover* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Factor-Two-Hardness-Threshold-for-Vertex-Cover-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
