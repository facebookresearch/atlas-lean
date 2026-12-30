# Gap reduction to independent sets in three-colourable graphs, as a statement

This is the statement that for each real $0<\delta<1/3$ there is a deterministic [finite-alphabet TM2](../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md) polynomial-time reduction for Boolean CNF of clause width at most three. Its input encoder is the identity on **all** binary words, and its output is a nonempty finite simple graph in full row-major adjacency-matrix encoding. A separate natural-coefficient polynomial bounds that encoded output length on every word. Encode a natural by framing its low-to-high `Nat.bits` (each bit $b$ is emitted as $1b$, terminated by $0$). Encode a signed literal by its sign followed by its framed variable name, and prefix clause and formula lists with their framed lengths. Encode a graph by its framed order followed by all adjacency entries. For any valid encoding of a satisfiable formula the graph admits a proper three-colouring; for any valid encoding of an unsatisfiable formula its largest independent set has size strictly less than $\delta$ times its order. The computation is total on words, but those last two requirements apply only to actual encoded formulas.

Status (9 December 2026): a proof has been claimed in OpenAI, *Hardness of finding large independent sets in three-colorable graphs*, OpenAI Math Release preprint OAI:Hardness-of-finding-large-independent-sets-in-three-colorable-graphs-September-24-2026, dated 24 September 2026, Theorem 1.1. The source is a preprint; no published version is listed.

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Remarks

The sources' claims beyond the statement above.

- Dinur, Mossel and Regev (SIAM J. Comput. 39(3) (2009), abstract) study the problem AprxColoring$(q,Q)$ of deciding, for a graph $G$, whether $\chi(G)\le q$ or $\chi(G)\ge Q$, and give hardness results for every pair of constants $3\le q<Q$: for $q\ge4$ from the 2-to-1 label cover of Khot (conjecturally NP-hard), and for $q=3$ from a variant of his conjecture of a particular shape.
- Bulín, Krokhin and Opršal (STOC 2019; abstract as given in arXiv:1811.00970v1) prove that for every $k\geq 3$, finding a $(2k-1)$-colouring of a $k$-colourable graph is NP-hard.

## Sources

- [Claimed statement: `OAI.LargeIndependentSets.mainTheoremReal`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/IndependentSets.lean#L76-L80) (not read; unverified)
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/106.md) (not read; unverified)
- OpenAI, [Hardness of finding large independent sets in three-colorable graphs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Hardness-of-finding-large-independent-sets-in-three-colorable-graphs-September-24-2026/Hardness-of-finding-large-independent-sets-in-three-colorable-graphs-September-24-2026.pdf), OpenAI Math Release preprint OAI:Hardness-of-finding-large-independent-sets-in-three-colorable-graphs-September-24-2026 (24 September 2026), Theorem 1.1 (not read; unverified). The source is a preprint; no published version is listed.
- Irit Dinur, Elchanan Mossel and Oded Regev, [Conditional hardness for approximate coloring](https://eccc.weizmann.ac.il/eccc-reports/2005/TR05-039/index.html), ECCC TR05-039 (2005); [SIAM Journal on Computing 39(3):843–873 (2009)](https://doi.org/10.1137/07068062X). Cited for posing the colouring question AprxColoring$(q,Q)$: given a graph $G$, decide whether $\chi(G)\le q$ or $\chi(G)\ge Q$, and under Remarks for its conditional hardness results (abstract); not a source for the statement above.
- Jakub Bulín, Andrei Krokhin and Jakub Opršal, [Algebraic approach to promise constraint satisfaction](https://doi.org/10.1145/3313276.3316300), Proceedings of the 51st Annual ACM SIGACT Symposium on Theory of Computing (STOC 2019), pp. 602–613; abstract as given in [arXiv:1811.00970v1](https://arxiv.org/abs/1811.00970v1) (same authors and title). Cited under Remarks only; not a source for the statement above.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
