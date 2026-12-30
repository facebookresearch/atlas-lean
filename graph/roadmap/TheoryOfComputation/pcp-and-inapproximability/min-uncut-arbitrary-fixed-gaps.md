# Arbitrary fixed gaps for Min-Uncut, as a statement

This is the statement that there is one deterministic finite-stack machine with finite stack alphabets computing a map $(K,\varphi)\mapsto (G,k)$ for every natural $K$ and every three-slot CNF formula $\varphi$. The variables have arbitrary natural names and literal repetitions are allowed. The output is a finite simple unweighted graph $G$ and an integer $k\ge1$. Let $u(G)$ be the minimum, over all Boolean vertex labelings, including constant labelings, of the number of edges with both endpoints on the same side, counting each unordered edge once. For $K\ge 2$, satisfiable formulas yield $u(G)\le k$ and unsatisfiable ones yield $Kk<u(G)$.

For each $K$, there are polynomials $p_K,q_K$ in the bit length of the formula alone bounding respectively the machine's runtime and the sum of the output vertex count and encoded output length. The machine gets $K$ in the input; this is not a claim that the bounds are polynomials in the joint input length. Use the syntax of a list of three-slot clauses, with a leading continuation bit per clause and a final zero; each literal is a sign bit, $1$ for a positive literal, followed by a framed canonical little-endian binary variable name. Framing a bit string replaces each bit $b$ by $1b$ and appends $0$. The input prepends framed $K$; the output is the framed vertex count, the full row-major Boolean adjacency table and the framed threshold. There is no guarantee stated for malformed words outside the typed input encoding.

Agarwal, Charikar, Makarychev and Makarychev (2005) note that Min UnCut and Min 2CNF Deletion are both known to be Max SNP-hard, and that "if the Unique Games Conjecture holds true, then Min 2CNF Deletion cannot be approximated within any constant factor"; Khot (2002) shows that his Unique Games Conjecture would make it NP-hard, for any $1/2<t<1$ and all sufficiently small $\epsilon>0$, to distinguish instances of 2-Linear-Equations mod 2 in which a $1-\epsilon$ fraction of the equations can be satisfied from those in which no assignment satisfies more than a $1-\epsilon^t$ fraction. A proof of the statement here has been claimed in an OpenAI preprint, "Constant-factor hardness of Min-UnCut" (23 September 2026).

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- The simple graph and encoded three-slot CNF models above.
- [Finite-alphabet TM2 with binary input and output](../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Expansion

Separate gap completeness and strict soundness on explicit simple graphs from exact transduction of the framed formula and adjacency table. Prove the bounds with $K$ fixed without assuming a polynomial bound uniform in its bit length.

## Related topics

- [The Max-Cut decision instance](../np-completeness/graph-coloring-and-partitioning/maximum-cut/max-cut-instance.md) uses a different graph representation and objective.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.MinUncut.main` in the challenge file [lean/ComparatorChallenges/MinUncut.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MinUncut.lean#L14-L126), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MinUncut.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/102.md)
- A. Agarwal, M. Charikar, K. Makarychev and Y. Makarychev, *$O(\sqrt{\log n})$ approximation algorithms for Min UnCut, Min 2CNF Deletion, and directed cut problems*, Proceedings of the 37th ACM Symposium on Theory of Computing (STOC 2005): Section 1; read in the author's copy, <https://konstantin.makarychev.net/pdf/minuncut.pdf>.
- S. Khot, *On the power of unique 2-prover 1-round games*, Proceedings of the 34th ACM Symposium on Theory of Computing (STOC 2002): abstract; read at <https://dl.acm.org/doi/10.1145/509907.510017>.
- OpenAI, *Constant-factor hardness of Min-UnCut* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Constant-factor-hardness-of-Min-UnCut-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
