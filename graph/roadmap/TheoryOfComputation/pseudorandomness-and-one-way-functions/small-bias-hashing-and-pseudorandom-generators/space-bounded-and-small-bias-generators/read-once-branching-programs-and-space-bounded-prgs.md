# Read-once branching program and space-bounded pseudorandom generator

A *read-once branching program* of width at most $w$ and length $\ell$ has layers $V_0, \dots, V_\ell$, each of at most $w$ vertices, a start vertex in $V_0$, a Boolean acceptance test on $V_\ell$, and for each vertex of $V_{i-1}$ one edge labelled $0$ and one labelled $1$ into $V_i$ (the two may have the same endpoint). On input $y \in \{0,1\}^\ell$ it starts at the start vertex, follows the edge labelled $y_i$ at step $i$, and accepts when the last vertex passes the test. A map $G : \{0,1\}^d \to \{0,1\}^\ell$ is *$(s, \varepsilon)$-pseudorandom* if for every such program $P$ of width at most $2^s$ and length $\ell$,

$$\bigl|\Pr[P(G(U_d)) = 1] - \Pr[P(U_\ell) = 1]\bigr| \le \varepsilon,$$

where $U_d$ and $U_\ell$ are uniform. The unique empty string is used when either length is zero, and no seed stretch or computational efficiency is required.

## Sources

- N. Nisan, "Pseudorandom Generators for Space-Bounded Computation", Combinatorica 12(4), 1992.
- O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge University Press, 2008.
- S. P. Vadhan, "Pseudorandomness", Foundations and Trends in Theoretical Computer Science 7(1-3), 2012.
