# Totally blocked feasible sets

Let $J = \{1, \dots, m\}$, $m \ge 1$, be a non-empty set of issues and $X \subseteq \{0, 1\}^m$ a set of *feasible evaluations*. $X$ is *non-degenerate* if for every $j \in J$ and $u \in \{0, 1\}$ some $x \in X$ has $x_j = u$. For $K \subseteq J$, a *$K$-evaluation* $(x_j)_{j \in K}$ is feasible if it is the restriction to $K$ of some element of $X$. A *minimally infeasible partial evaluation* (MIPE) is an infeasible $K$-evaluation, for some $K \subseteq J$, all of whose restrictions to proper subsets of $K$ are feasible.

The graph $G_X$ has the $2m$ vertices $u_j$ ($u \in \{0,1\}$, $j \in J$), read "position $u$ on issue $j$". There is an arc $u_k \to v_\ell$ exactly when $k \ne \ell$ and some MIPE $(x_j)_{j \in K}$ has $\{k, \ell\} \subseteq K$, $x_k = u$ and $x_\ell = 1 - v$. A non-degenerate $X$ is *totally blocked* if $G_X$ is strongly connected: there is a directed path from every vertex to every vertex, including from $u_k$ to $v_k$ for $u \ne v$.

## Depends on

None.

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- E. Dokow and R. Holzman, "Aggregation of binary evaluations", *Journal of Economic Theory* 145(2) (2010), 495–511, <https://doi.org/10.1016/j.jet.2007.10.004>; published version, on R. Holzman's Technion page: <https://holzman.net.technion.ac.il/files/2012/09/jetagg.pdf>. Section 2, definitions of non-degeneracy, MIPEs, the graph $G_X$ and total blockedness (a notion due to Nehring and Puppe).
