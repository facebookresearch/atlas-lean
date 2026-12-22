# Graph isomorphism in polynomial time

Can isomorphism of finite graphs be decided in deterministic polynomial time? Babai's algorithm decides it in quasi-polynomial time $\exp((\log n)^{O(1)})$ on $n$-vertex graphs; whether a bound $n^{O(1)}$ holds is open.

The input is a pair of undirected graphs $G_1 = (V, E_1)$ and $G_2 = (V, E_2)$ on the vertex set $V = \{1, \dots, n\}$, $n \ge 0$, given by their adjacency matrices, so the input length is $\Theta(n^2)$. The pair is a yes-instance when some bijection $\pi : V \to V$ satisfies $\{u, v\} \in E_1 \iff \{\pi(u), \pi(v)\} \in E_2$ for all $u, v \in V$.

**Question.** Is there a deterministic multitape Turing machine that decides this problem in time $n^{O(1)}$, that is, is graph isomorphism in $\mathsf{P}$?

The directed version reduces to the undirected one and conversely by polynomial-time many-one reductions, so the question does not depend on this choice. It is distinct from the question whether graph isomorphism is $\mathsf{NP}$-complete.

## Depends on

- [Directed graph isomorphism as a decision problem](../graph-iso-dec.md)
- [The complexity class P](../../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

None.

## What would settle it

- A deterministic polynomial-time algorithm, or a polynomial-time canonical form, for graph isomorphism would settle the question positively.
- A proof that graph isomorphism is not in $\mathsf{P}$ would imply $\mathsf{P} \ne \mathsf{NP}$, since the problem is in $\mathsf{NP}$.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Babai's algorithm runs in time $\exp((\log n)^{O(1)})$ (see [Babai's theorem: graph isomorphism in quasipolynomial time](../../../../fine-grained-complexity/graph-isomorphism-in-quasipolynomial-time/conjecture-holds.md)), extended to canonical forms by Babai in 2019; the earlier general bound was $\exp(O(\sqrt{n \log n}))$ (Babai and Luks). Graphs of bounded degree are handled in polynomial time by Luks. Graph isomorphism is in $\mathsf{NP} \cap \mathsf{coAM}$ (see [Graph isomorphism is in NP and coAM](../graph-iso-in-np-coam.md)) and in the low hierarchy (Schöning), so it is not $\mathsf{NP}$-complete unless the polynomial hierarchy collapses; Torán shows it is hard for several classes inside $\mathsf{P}$ under $\mathsf{AC}^0$ reductions. Isomorphism of groups given by multiplication tables reduces to graph isomorphism and is solvable in time $n^{O(\log n)}$ (Miller); no polynomial-time algorithm is known for it.

## Sources

- L. Babai, "Graph isomorphism in quasipolynomial time", *Proceedings of the 48th Annual ACM Symposium on Theory of Computing (STOC 2016)*, 684–697, https://doi.org/10.1145/2897518.2897542; arXiv:1512.03547v2.
- L. Babai, "Canonical form for graphs in quasipolynomial time: preliminary report", *Proceedings of the 51st Annual ACM Symposium on Theory of Computing (STOC 2019)*, 1237–1246, https://doi.org/10.1145/3313276.3316356.
- L. Babai and E. M. Luks, "Canonical labeling of graphs", *Proceedings of the 15th Annual ACM Symposium on Theory of Computing (STOC 1983)*, 171–183, https://doi.org/10.1145/800061.808746.
- E. M. Luks, "Isomorphism of graphs of bounded valence can be tested in polynomial time", *Journal of Computer and System Sciences* 25(1) (1982), 42–65, https://doi.org/10.1016/0022-0000(82)90009-5.
- U. Schöning, "Graph isomorphism is in the low hierarchy", *Journal of Computer and System Sciences* 37(3) (1988), 312–323, https://doi.org/10.1016/0022-0000(88)90010-4.
- J. Torán, "On the hardness of graph isomorphism", *SIAM Journal on Computing* 33(5) (2004), 1093–1108, https://doi.org/10.1137/S009753970241096X.
- G. L. Miller, "On the n^{log n} isomorphism technique: a preliminary report", *Proceedings of the 10th Annual ACM Symposium on Theory of Computing (STOC 1978)*, 51–58, https://doi.org/10.1145/800133.804331.
