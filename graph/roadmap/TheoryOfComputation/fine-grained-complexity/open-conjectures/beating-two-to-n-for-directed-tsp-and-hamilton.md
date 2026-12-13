# Beating Bellman–Held–Karp for Directed TSP and Hamiltonicity

It is open whether the traveling salesperson problem with arbitrary asymmetric integer distances on $n$ cities, or even Hamiltonicity of $n$-vertex directed graphs, can be solved in time $O((2-\varepsilon)^n)$ for a constant $\varepsilon > 0$, improving the dynamic programme of Bellman and of Held and Karp.

*Directed Hamiltonicity:* given a directed graph $D$ on $n$ vertices, decide whether $D$ has a directed cycle that visits every vertex exactly once. *Asymmetric TSP:* given nonnegative integers $d(i, j)$ for ordered pairs $i \ne j$ in $\{1, \dots, n\}$, each of at most $b$ bits, compute the minimum of $\sum_{k=1}^{n} d(\pi(k), \pi(k+1))$ over cyclic orderings $\pi$ of $\{1, \dots, n\}$, indices taken modulo $n$. Write $O^*(T)$ for $T \cdot \mathrm{poly}(n, b)$.

**Questions.** (1) Is there $\varepsilon > 0$ and an algorithm solving Asymmetric TSP in time $O^*((2-\varepsilon)^n)$? (2) The same for Directed Hamiltonicity, in time $O((2-\varepsilon)^n)$.

Question (2) is the special case of (1) with $d(i, j) = 0$ for arcs and $1$ otherwise, since a tour of cost $0$ is a Hamiltonian cycle, so a positive answer to (1) gives one to (2). Deterministic and bounded-error randomized algorithms give separate questions, and question (1) with arbitrary weights is separate from the unweighted question (2).

## Depends on

- [The directed Hamiltonian cycle decision problem](../../np-completeness/paths-cycles-and-subgraphs/directed-hamiltonian-cycle/hamiltonian-cycle-directed-dec.md)
- [The asymmetric traveling salesperson decision problem](../../np-completeness/paths-cycles-and-subgraphs/asymmetric-traveling-salesperson-problem/asymmetric-tsp-dec.md)

## Proof depends on

None.

## What would settle it

An algorithm meeting the bound settles the corresponding question positively. A negative answer cannot be expected unconditionally (it implies $\mathsf{P} \ne \mathsf{NP}$); a conditional one would derive a $2^{n-o(n)}$ or $2^{\Omega(n^{1-\delta})}$ bound from a surviving fine-grained hypothesis (note that SETH and the fixed-width Set Cover Conjecture have late-2026 refutation preprints noted below).

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. The Bellman and Held-Karp dynamic programme runs in time $O(n^2 2^n)$ arithmetic operations. Faster algorithms exist only for restricted versions: Björklund decides undirected Hamiltonicity in randomized time $O(1.657^n)$, Björklund and Husfeldt compute the parity of the number of directed Hamiltonian cycles in time $O(1.619^n)$, and Nederlof solves TSP on bipartite graphs in time $O(1.9999^n)$ under the assumption that square matrix multiplication takes quadratic time. Woeginger lists the TSP question in his surveys of exact algorithms. Koana and Kumabe claim, in an unrefereed preprint (arXiv:2609.39062v2), a randomized $O^*(1.9133^n)$-time algorithm for Directed Hamiltonicity; if correct, it answers question (2) for bounded-error randomized algorithms only, and Kumabe and Nederlof (arXiv:2612.05927, December 2026, unrefereed) further claim a $2^{O(n(\log\log n)^2/\sqrt{\log n})}$-time algorithm for Directed Hamiltonicity by combining container-based sparsification with the late-2026 ETH refutations (Mazor and Pass, ECCC TR26-347, unrefereed). Even if both unrefereed Directed Hamiltonicity claims hold, question (1) for arbitrary-weight Asymmetric TSP remains open.

## Sources

- R. Bellman, "Dynamic programming treatment of the travelling salesman problem", *Journal of the ACM* 9(1) (1962) 61-63, [doi:10.1145/321105.321111](https://doi.org/10.1145/321105.321111).
- M. Held, R. M. Karp, "A dynamic programming approach to sequencing problems", *Journal of SIAM* 10(1) (1962) 196-210, [doi:10.1137/0110015](https://doi.org/10.1137/0110015).
- G. J. Woeginger, "Exact algorithms for NP-hard problems: a survey", in *Combinatorial Optimization — Eureka, You Shrink!*, LNCS 2570 (2003) 185-207, [doi:10.1007/3-540-36478-1_17](https://doi.org/10.1007/3-540-36478-1_17).
- A. Björklund, "Determinant sums for undirected Hamiltonicity", *SIAM Journal on Computing* 43(1) (2014) 280-299, [doi:10.1137/110839229](https://doi.org/10.1137/110839229).
- A. Björklund, T. Husfeldt, "The parity of directed Hamiltonian cycles", *FOCS 2013*, [doi:10.1109/FOCS.2013.83](https://doi.org/10.1109/FOCS.2013.83).
- T. Koana, S. Kumabe, "Breaking the 2^n barrier for directed Hamiltonicity", unrefereed preprint, arXiv:2609.39062v2.
- J. Nederlof, "Bipartite TSP in o(1.9999^n) time, assuming quadratic time matrix multiplication", *STOC 2020*, [doi:10.1145/3357713.3384264](https://doi.org/10.1145/3357713.3384264).
- S. Kumabe and J. Nederlof, "Subexponential-Time Algorithms for $k$-Set Cover and Hamiltonicity via Containers", unrefereed preprint, [arXiv:2612.05927](https://arxiv.org/abs/2612.05927).
- N. Mazor and R. Pass, "Counting from Geographic Information Retrieval: An Elementary Refutation of ETH", *ECCC* TR26-347 (November 2026, unrefereed), [ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/).
