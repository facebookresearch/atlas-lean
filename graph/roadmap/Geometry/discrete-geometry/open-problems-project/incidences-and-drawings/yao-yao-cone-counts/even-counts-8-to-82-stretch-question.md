# Which even Yao–Yao cone counts from 8 to 28, or from 32 to 82 and not divisible by six, admit a uniform stretch bound?

Let $K$ consist of the even integers $k$ with $8\le k\le 28$ and the even integers $k$ with $32\le k\le 82$ that are not multiples of $6$:

$$K=\{8,10,12,\dots,28\}\cup\{32,34,38,40,44,46,50,52,56,58,62,64,68,70,74,76,80,82\}.$$

**Question.** For which $k\in K$ is there a finite $t_k$ such that, for every finite set $P$ of distinct points in the Euclidean plane, the graph $YY_k(P)$ is a geometric $t_k$-spanner?

All points use the same $k$ cones of angle $2\pi/k$, the first starting at the positive horizontal ray, and each cone contains its starting ray in counterclockwise order and not its ending ray, as in Damian, Iacono and Winslow's §2. Distance ties in the Yao step and in the pruning step are broken arbitrarily, as in their §1. The bound $t_k$ may depend on $k$ but not on $P$. A stretch bound for a single point set, the [degree bound $2k$](../degree-bound-for-yao-yao-graphs.md), or a statement about the region in which a path lies, with no bound on its length, does not answer the question.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), with the convention above.
- [Geometric spanner](../../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md), with Euclidean edge lengths.

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. Damian, Iacono and Winslow leave the spanning ratios of $YY_k$ open for exactly the 29 counts in $K$ (§6, p. 11 of the author version). They credit M. Damian, *Cone-based spanners of constant degree*, Computational Geometry 68 (2018), 48–61, with a spanning ratio of $16.76$ for $YY_{30}$ (§1, p. 2). The Open Problems Project's entry for problem 70, revised on 11 December 2026, lists 30 even counts as open: the 29 in $K$ and also $k=30$. It is a problem list, and no settling source backs its inclusion of $k=30$.

For counts outside $K$, see the pages on [odd counts from 3](../odd-yao-yao-nonspanner-proof/odd-cone-counts-have-unbounded-yao-yao-stretch.md), whose sectors contain their ending ray instead, on [six cones](six-cone-yao-yao-nonspanner.md), on [multiples of six from 36](multiple-of-six-yao-yao-spanners.md) and on [even counts from 84](../large-even-yao-yao-spanner-proof/large-even-yao-yao-spanner-theorem.md), and the [folder page](README.md).

## Sources

- M. Damian, J. Iacono and A. Winslow, [*Spanning Properties of Theta–Theta-6*](https://doi.org/10.1007/s00373-020-02135-2), Graphs and Combinatorics 36 (2020), 525–538, read as the [author version, arXiv:1808.04744v1](https://arxiv.org/abs/1808.04744v1): §1 (p. 1) for ties, §2 (pp. 2–3) for the cone convention, and §6 (p. 11) for the counts in $K$.
- [The Open Problems Project, problem 70](https://topp.openproblem.net/p70), Statement and Status/Conjectures, entry revised 11 December 2026.
