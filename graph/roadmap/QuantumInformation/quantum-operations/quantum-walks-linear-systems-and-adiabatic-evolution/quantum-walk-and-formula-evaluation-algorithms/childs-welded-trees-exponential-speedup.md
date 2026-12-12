# Childs–Cleve–Deotto–Farhi–Gutmann–Spielman: exponential speedup by a quantum walk

On randomly welded binary trees with randomly named vertices, a continuous-time quantum walk finds the exit vertex with polynomially many queries to the neighbour oracle, while every classical algorithm with subexponentially many queries finds it only with exponentially small probability.

**Theorem (Childs–Cleve–Deotto–Farhi–Gutmann–Spielman, 2003).** Let $n \ge 2$. A welded-tree graph $G_n$ consists of two complete binary trees of depth $n$, with roots ENTRANCE and EXIT, whose $2 \cdot 2^n$ leaves are joined by a cycle that alternates between the leaves of the two trees; $G_n$ has $2^{n+2} - 2$ vertices, and every vertex other than the two roots has degree $3$. An instance is $G_n$ together with an injective naming of its vertices by strings in $\{0,1\}^{2n} \setminus \{\bot\}$, where $\bot$ is a fixed reserved string (possible since $2^{2n} - 1 \ge 2^{n+2} - 2$ for $n \ge 2$), and a proper colouring of its edges by a bounded number of colours fixed by the construction. The oracle, given a string $a \in \{0,1\}^{2n}$ and a colour $c$, returns the name of the neighbour of the vertex named $a$ along its edge of colour $c$, and returns $\bot$ if $a$ names no vertex or that vertex has no edge of colour $c$. The algorithm is given the name of ENTRANCE and must output the name of EXIT.

1. (Quantum algorithm.) There is a quantum algorithm making $\mathrm{poly}(n)$ oracle queries that, on every instance, outputs the name of EXIT with probability at least $2/3$. It runs the walk $e^{-iAt}$, with $A$ the adjacency matrix, from ENTRANCE for a time $t$ drawn uniformly from an interval of length polynomial in $n$; one run, measured in the vertex basis, yields EXIT with probability at least $1/\mathrm{poly}(n)$. A candidate is checked with $O(1)$ classical queries, since EXIT is the unique vertex other than ENTRANCE of degree $2$, so $\mathrm{poly}(n)$ independent runs reach success probability $2/3$.
2. (Classical lower bound.) For all sufficiently large $n$, let the instance be random: the alternating cycle (the weld) and the naming are chosen uniformly at random, and the edge colouring is fixed by the construction. Then every classical randomized algorithm making at most $2^{n/6}$ queries outputs the name of EXIT with probability at most $4 \cdot 2^{-n/6}$, the probability taken jointly over the random weld, the random naming and the algorithm's coins.

## Expansion

Every vertex at distance $j$ from ENTRANCE has the same number of neighbours at distance $j - 1$ and $j + 1$, for every alternating weld. So the walk $e^{-iAt}$ started at ENTRANCE stays in the $(2n+2)$-dimensional span of the uniform superpositions over these columns. There it is a walk on a line with a defect at the weld. Its spectral analysis gives inverse-polynomial average probability at EXIT over a polynomially long random time. The walk is simulated with polynomially many queries by simulating the sparse Hamiltonian $A$ given by the coloured neighbour oracle. The classical bound reduces any algorithm to one exploring an embedded random binary tree. Before it finds EXIT or a cycle, the names it has seen are uniformly random and carry no information. A cycle or EXIT is reached within $2^{n/6}$ queries only with probability $O(2^{-n/6})$.

Key unstated prerequisites needed before this node is ready for formalization:

- The column-space reduction of the walk on welded trees, valid for every alternating weld, and the spectral analysis of the line with a defect, giving the one-run success bound.
- Simulation of a sparse Hamiltonian given by an edge-coloured neighbour oracle, with the simulation error added to the failure probability.
- Verification of the EXIT candidate by its degree, and amplification by independent repetition.
- The classical query lower bound via the random embedding game, over the joint distribution of weld, names and coins.

## Depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](../../hamiltonian-simulation-and-product-formulas/hamiltonian-simulation-problem.md)

## Proof depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](../../hamiltonian-simulation-and-product-formulas/hamiltonian-simulation-problem.md)

## Sources

- A. M. Childs, R. Cleve, E. Deotto, E. Farhi, S. Gutmann and D. A. Spielman, “Exponential algorithmic speedup by a quantum walk”, *Proceedings of the thirty-fifth annual ACM symposium on Theory of computing* (2003), 59–68, [doi:10.1145/780542.780552](https://doi.org/10.1145/780542.780552) (the quantum walk algorithm theorem with its column-space analysis, and the classical lower-bound theorem: at most $2^{n/6}$ queries succeed with probability at most $4 \cdot 2^{-n/6}$ over the random weld, names and coins).
