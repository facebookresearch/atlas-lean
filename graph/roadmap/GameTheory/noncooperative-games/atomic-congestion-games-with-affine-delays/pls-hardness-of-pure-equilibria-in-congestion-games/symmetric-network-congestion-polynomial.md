# Symmetric network congestion games admit polynomial-time pure equilibria

There is a polynomial-time algorithm that, on every feasible input of the following kind, computes a pure Nash equilibrium of the symmetric network congestion game together with the minimum-cost flow behind it. The input, encoded as lists of binary numbers, gives a directed multigraph on the vertices $0, \dots, m$ with distinct source $s$ and sink $t$, a player count $k$ in unary, and for every arc $e$ an explicit table of $k$ nonnegative rational delays $d_e(1) \le \dots \le d_e(k)$; it is feasible when some directed path leads from $s$ to $t$. Each of the $k$ players chooses a simple directed $s$–$t$ path. On every such input the algorithm returns:

- a minimum-cost integral flow of value $k$ in the graph obtained by replacing each arc $e$ by $k$ parallel unit-capacity copies with costs $d_e(1), \dots, d_e(k)$, in which the copies used on each arc $e$ are the first $\ell_e$, where $\ell_e$ is the number of players whose path uses $e$;
- a decomposition of this flow into $k$ simple player paths, one for each player.

The flow's cost equals the Rosenthal potential $\sum_e \sum_{j=1}^{\ell_e} d_e(j)$ of the resulting path profile; that profile minimizes the potential over all profiles and is a pure Nash equilibrium.

## Remarks

The source's claims beyond the statement above. Fabrikant, Papadimitriou and Talwar define a congestion game with a delay function $d$ from $E \times \{1, \dots, n\}$ to the integers, each $d_e(j)$ nondecreasing in $j$, and with $f_s(e) = |\{i : e \in s_i\}|$ (Section 2, "Definitions and notation", p. 605). In proving their Theorem 1 (Rosenthal) they take the potential $\varphi(s) = \sum_e \sum_{j=1}^{f_s(e)} d_e(j)$ (p. 606). Their Theorem 2 gives, for symmetric network congestion games, an algorithm that computes a pure Nash equilibrium in polynomial time. In its proof the algorithm computes an optimum of $\varphi(s)$, which, being a local optimum too, yields a pure Nash equilibrium $\hat s$; it works by reduction to min-cost flow, replacing each edge $e$ of the network $N = (V,E,a,b)$ by $n$ parallel copies joining its two endpoints, each of capacity $1$, with costs $d_e(1), \dots, d_e(n)$, so that each integer min-cost flow of the modified network is a game state that minimizes $\varphi(s)$ (Section 3, "The Algorithm", p. 606).

## Sources

- A. Fabrikant, C. Papadimitriou, K. Talwar, "The Complexity of Pure Nash Equilibria", Proceedings of the 36th ACM Symposium on Theory of Computing (STOC 2004), Section 2, "Definitions and notation", and Section 3, Theorem 2 with its proof.
