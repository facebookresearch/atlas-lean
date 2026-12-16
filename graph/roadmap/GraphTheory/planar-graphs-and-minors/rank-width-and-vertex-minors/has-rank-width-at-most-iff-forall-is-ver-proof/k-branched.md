# Branchings and $k$-branched vertex sets

Let $G$ be a finite simple graph, let $(A, B)$ be a partition of its vertex set with $B$ nonempty,
and let $k$ be an integer. A branching of $B$ is a triple $(T, r, L)$ in which $T$ is a tree whose
nodes all have degree one or three, $r$ is a fixed leaf of $T$, and $L$ is a bijection from $B$ onto
the set of leaves of $T$ other than $r$. For an edge $e$ of $T$, let $T_e$ be the set of vertices
$x \in B$ such that $L(x)$ lies in the component of $T \setminus e$ that does not contain $r$. The
set $B$ is $k$-branched if it has a branching $(T, r, L)$ with $\rho_G(T_e) \le k$ for every edge
$e$ of $T$, where $\rho_G$ is the [cut-rank function](../cut-rank.md) of $G$.

## Depends on

- [Cut-rank function](../cut-rank.md)

## Sources

- S. Oum, *Rank-width and vertex-minors*, J. Combin. Theory Ser. B 95 (2005) 79–100; read in the author's revised preprint of 18 April 2005 (https://sangil.dimag.kr/pdf/vertexminor-revision.pdf), whose numbering is cited here, Section 5, definitions of a branching and of $k$-branched sets, p. 17; not confirmed against the published text.
