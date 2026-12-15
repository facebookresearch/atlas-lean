# A side is $k$-branched when the other side has no lowering partition into three parts

Let $G$ be a finite simple graph of rank-width exactly $k$, so that $G$ has
[rank-width at most](../has-rank-width-at-most.md) $k$ but not at most $k - 1$, and let $(A, B)$ be a
partition of $V(G)$ with $\rho_G(A) \le k$, where $\rho_G$ is the
[cut-rank function](../cut-rank.md). If there is no partition $(A_1, A_2, A_3)$ of $A$ (parts may be
empty, as in the source's proof) with $\rho_G(A_i) < \rho_G(A)$ for all $i \in \{1, 2, 3\}$, then $B$
is [$k$-branched](k-branched.md).

The source adapts a proof of Geelen, Gerards, Robertson and Whittle for matroids. Starting from a
[rank-decomposition](../rank-decomposition.md) of $G$ of width $k$, it orients each edge of the
decomposition tree towards a side whose intersection with $B$ has cut-rank at most $k$, finds by
[submodularity of cut-rank](../cut-rank-inter-add-cut-rank-union-le.md) a node of degree three
towards which every edge points, and cuts the tree there to obtain a branching of $B$.

## Remarks

- The proof of Lemma 5.3 (p. 20) applies this lemma to a graph $G \setminus v$ of which it knows only
  that, as a proper pivot-minor, it has rank-width at most $k$; the proof of Theorem 5.4 (p. 21)
  likewise speaks of rank-width $k$ for such a graph. The printed proof of this lemma (p. 18) starts
  from a rank-decomposition of $G$ of width $k$.

## Depends on

- [Rank-width at most $k$](../has-rank-width-at-most.md)
- [Cut-rank function](../cut-rank.md)
- [Branchings and $k$-branched vertex sets](k-branched.md)

## Proof depends on

- [Rank-decomposition](../rank-decomposition.md)
- [Cut-rank is submodular](../cut-rank-inter-add-cut-rank-union-le.md)

## Sources

- S. Oum, *Rank-width and vertex-minors*, J. Combin. Theory Ser. B 95 (2005) 79–100; read in the author's revised preprint of 18 April 2005 (https://sangil.dimag.kr/pdf/vertexminor-revision.pdf), whose numbering is cited here, Lemma 5.1, p. 18, with its proof and Claims 5.1.1 and 5.1.2, pp. 18–19; not confirmed against the published text.
