# Arbitrary fixed gaps for Min-UnCut, as a statement

There is one map from natural numbers $K$ and three-slot CNF formulas to Min-UnCut instances on explicit simple graphs, with completeness and strict soundness for every $K \ge 2$, that one finite-stack machine computes on framed codes with, for each fixed $K$, time and output size polynomial in the bit length of the formula.

**Statement.** There is a map $R$ from pairs $(K, \varphi)$ of a natural number and a [three-slot CNF formula](min-uncut-three-slot-cnf-and-framed-code.md) to [Min-UnCut instances](min-uncut-explicit-simple-graph-instances.md) such that

- $R$ has the [fixed-gap property](min-uncut-fixed-gap-reduction-maps.md): for every $K \ge 2$, satisfiable formulas $\varphi$ give $R(K, \varphi) = (G, k)$ with $u(G) \le k$, and unsatisfiable ones give $K\,k < u(G)$; and
- $R$ is [transduced with fixed-$K$ bounds](min-uncut-framed-machine-transduction.md) by one finite-alphabet machine, which receives $K$ as part of its input, with polynomials $p_K$ and $q_K$ bounding, in the length of the framed code of the formula alone, its running time and the sum of the output vertex count and the length of the output code.

The same map $R$ and the same machine serve every $K$, with the polynomials depending on $K$. The statement asserts no polynomial bound uniform in the bit length of $K$, and no behaviour of the machine on words outside the typed input code.

## Depends on

- [Fixed-gap maps from three-slot CNF formulas to Min-UnCut instances](min-uncut-fixed-gap-reduction-maps.md)
- [Finite-stack transduction of framed Min-UnCut inputs and outputs with fixed-$K$ bounds](min-uncut-framed-machine-transduction.md)

## Proof depends on

- The gap analysis and the machine implementation of the cited checked development: its frontend transduction of the formula, its core machine producing the graph, and its yes and no lemmas, composed for each fixed $K$.

## Remarks

The source's claims beyond the statement above. Agarwal, Charikar, Makarychev and Makarychev (2005) note that Min UnCut and Min 2CNF Deletion are both known to be Max SNP-hard, and that "if the Unique Games Conjecture holds true, then Min 2CNF Deletion cannot be approximated within any constant factor" (Section 1); Khot (2002) shows that his Unique Games Conjecture would make it NP-hard, for any $1/2<t<1$ and all sufficiently small $\epsilon>0$, to distinguish instances of 2-Linear-Equations mod 2 in which a $1-\epsilon$ fraction of the equations can be satisfied from those in which no assignment satisfies more than a $1-\epsilon^t$ fraction (abstract). A proof of the statement here has been claimed in an OpenAI preprint, "Constant-factor hardness of Min-UnCut" (23 September 2026). The source is an unrefereed preprint.

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Related topics

- [The Max-Cut decision instance](../../np-completeness/graph-coloring-and-partitioning/maximum-cut/max-cut-instance.md) uses a different graph representation and objective.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.MinUncut.main` in the challenge file [lean/ComparatorChallenges/MinUncut.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MinUncut.lean#L14-L126), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MinUncut.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/102.md)
- A. Agarwal, M. Charikar, K. Makarychev and Y. Makarychev, *$O(\sqrt{\log n})$ approximation algorithms for Min UnCut, Min 2CNF Deletion, and directed cut problems*, Proceedings of the 37th ACM Symposium on Theory of Computing (STOC 2005): Section 1; read in the author's copy, <https://konstantin.makarychev.net/pdf/minuncut.pdf>.
- S. Khot, *On the power of unique 2-prover 1-round games*, Proceedings of the 34th ACM Symposium on Theory of Computing (STOC 2002): abstract; read at <https://dl.acm.org/doi/10.1145/509907.510017>.
- OpenAI, *Constant-factor hardness of Min-UnCut* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Constant-factor-hardness-of-Min-UnCut-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
