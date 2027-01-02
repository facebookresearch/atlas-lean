# A vertex cover approximation below factor two yields a 3SAT decider, as a statement

Fix a real $1\le\alpha<2$. This is the statement that if one deterministic polynomial-time finite-stack machine with finite stack alphabets takes any finite simple unweighted graph to a list of distinct valid vertices meeting every edge, with list length at most $\alpha$ times the minimum cover size, then there is a deterministic polynomial-time finite-stack machine with finite stack alphabets that accepts precisely the raw words decoding to satisfiable three-slot CNFs. The input representation uses framed binary vertex count, all vertex names, edge count and distinct increasing endpoint pairs; the list output is framed binary length followed by framed names. Both time bounds refer to their own original bit inputs. No assumption that $\mathsf P\ne\mathsf{NP}$ occurs in the implication.

Khot and Regev (2008) showed, based on Khot's Unique Games Conjecture, that vertex cover is hard to approximate within any constant factor better than $2$; Khot, Minzer and Safra (2023) state, as an implication of their 2-to-2 Games Theorem, that Vertex Cover is NP-hard to approximate within a factor strictly less than $\sqrt2$. A proof of the statement here has been claimed in an OpenAI preprint, "The Factor-Two Hardness Threshold for Vertex Cover" (23 September 2026).

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- The finite-alphabet transducer for an explicit cover and the raw three-slot SAT language above.
- [Finite-alphabet TM2 with binary input and output](../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Proof depends on

- [Strict vertex cover density gaps from binary 3SAT, as a statement](vertex-cover-strict-density-gap.md)

## Expansion

Certify exact rational threshold comparison, chosen independently of the input, and composition on the actual graph and list encodings. Transport the feasibility and list length clauses, rather than treating an arbitrary objective-value estimate as an explicit cover algorithm.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.VertexCover.every_fixed_factor_below_two` in the challenge file [lean/ComparatorChallenges/VertexCover.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VertexCover.lean#L5-L150), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VertexCover.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/102.md)
- S. Khot and O. Regev, *Vertex cover might be hard to approximate to within $2-\varepsilon$*, Journal of Computer and System Sciences (2008): abstract; read in the authors' copy, <https://cs.nyu.edu/~khot/papers/vc_hard.pdf>.
- S. Khot, D. Minzer and M. Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, Annals of Mathematics 198 (2023), 1–92: abstract, <https://annals.math.princeton.edu/2023/198-1/p01>; Section 1 read in ECCC TR18-006, revision 2, <https://eccc.weizmann.ac.il/report/2018/006/revision/2/download/>.
- OpenAI, *The Factor-Two Hardness Threshold for Vertex Cover* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Factor-Two-Hardness-Threshold-for-Vertex-Cover-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
