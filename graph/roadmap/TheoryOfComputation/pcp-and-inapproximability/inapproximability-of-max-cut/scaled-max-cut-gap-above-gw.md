# Scaled Max-Cut gaps above the Goemans–Williamson constant, as a statement

Let $\alpha_{\mathrm{GW}}=\inf_{-1\le\rho<1}2\arccos(\rho)/(\pi(1-\rho))$. This is the statement that for each real $\alpha$ with $\alpha_{\mathrm{GW}}<\alpha\le1$, there are rational numbers $a>0$ and $b\ge0$ with $b<\alpha a$ and one deterministic finite-stack machine with finite stack alphabets. In polynomial time in the original input bit length it takes a binary word $x$ to a finite simple unweighted graph $G_x$ and a positive integer $Q_x$. If $x$ encodes a satisfiable three-slot CNF, then $\operatorname{MaxCut}(G_x)/Q_x\ge a$; for every other word, including malformed encodings, $\operatorname{MaxCut}(G_x)/Q_x\le b$. The maximum is over Boolean partitions and counts each crossing unordered edge once. The output starts with the framed binary vertex count and the framed scale and then lists the full row-major Boolean adjacency table. The scale need not be the edge count.

Input clauses have three signed literals with canonically framed little-endian binary natural variable names (a leading $1$ per digit and a closing $0$); each signed literal consists of the sign bit, $1$ for a positive literal, followed by its framed name; a leading $1$ introduces each clause and $0$ ends the clause list. Decoding requires exhaustion of the input.

Khot, Kindler, Mossel and O'Donnell (2007) reduce the Unique Games problem to approximating Max-Cut within $\alpha_{\mathrm{GW}}+\varepsilon$ for every $\varepsilon>0$, so that the Goemans–Williamson algorithm is optimal if the Unique Games Conjecture holds. A proof of the statement here has been claimed in an OpenAI preprint, "A Direct Proof of Optimal Max-Cut Hardness" (23 September 2026).

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- [The Goemans–Williamson constant](../../../ComputerScience/approximation-algorithms/goemans-williamson-max-cut-algorithm/gw-constant.md); the change of variable $\rho=\cos\theta$ identifies the infimum domains.
- [Finite-alphabet TM2 with binary input and output](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Proof depends on

- [Binary 3SAT gap reduction to simple translation unique games, as a statement](../pcp-constructions/translation-unique-games-binary-sat-gap.md)
- [The Max-Cut gap ratio over negative correlations](max-cut-gap-ratio-negative-correlations.md)

## Expansion

Use the negative-correlation gap ratio to choose real thresholds with strict slack, then separate the rational threshold certificate from the choice of real approximation factor. Establish completeness and soundness for the reduction from translation unique games, and prove that conversion to a simple unweighted graph preserves both bounds with a positive integer scale. Implement the reduction in the finite-stack model with the stated binary interface, including the soundness bound for malformed input. The ordinary no-PTAS theorem supplies neither the required thresholds nor the output contract.

## Related topics

- [MAX-CUT feasibility](../../np-completeness/graph-coloring-and-partitioning/maximum-cut/max-cut-feasible.md) describes the decision predicate, not the scaled reduction output.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.OptimalMaxCut.main` in the challenge file [lean/ComparatorChallenges/OptimalMaxCut.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OptimalMaxCut.lean#L5-L154), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OptimalMaxCut.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/102.md)
- S. Khot, G. Kindler, E. Mossel and R. O'Donnell, *Optimal inapproximability results for MAX-CUT and other 2-variable CSPs?*, SIAM Journal on Computing 37 (2007), 319–357: abstract; read in the authors' copy, <https://cs.nyu.edu/~khot/papers/maxcut.pdf>.
- OpenAI, *A Direct Proof of Optimal Max-Cut Hardness* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Direct-Proof-of-Optimal-Max-Cut-Hardness-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
