# Holant problems and planar matchgate signatures

A Holant problem $\mathrm{Holant}(\mathcal{F})$ evaluates the partition function over edge assignments of a graph with vertex constraint functions from $\mathcal{F}$; matchgates are planar weighted graphs whose boundary signatures encode weighted perfect matchings.

## Definition

Let $\mathcal{F}$ be a set of complex-valued functions (*signatures*) $f : \{0, 1\}^{d_f} \to \mathbb{C}$. A *signature grid* $\Omega = (G, \mathcal{F}, \pi)$ consists of a finite graph $G = (V, E)$ together with an assignment $\pi$ attaching a signature $f_v \in \mathcal{F}$ of arity $\deg(v)$ to each vertex $v \in V$ (with an ordering of incident edges). The *Holant value* is the partition function

$$
\mathrm{Holant}_\Omega = \sum_{\sigma : E \to \{0, 1\}} \prod_{v \in V} f_v\bigl(\sigma|_{E(v)}\bigr).
$$

For a bipartite signature grid $(G = (U, W, E), \mathcal{F} \mid \mathcal{G})$, vertices in $U$ take signatures in $\mathcal{F}$ and vertices in $W$ take signatures in $\mathcal{G}$; taking $\mathcal{F} = \mathcal{G} = \{\mathrm{EXACT}_1\}$ on both sides recovers the number of perfect matchings (the permanent of the biadjacency matrix). A *planar matchgate* $\Gamma = (H, X)$ is a planar edge-weighted graph $H$ with $k$ external boundary nodes $X$ on the outer face whose *standard signature* assigns each $z \in \{0, 1\}^k$ the weighted sum of perfect matchings of $H \setminus \{x_i : z_i = 1\}$.

## Depends on

- [The 0-1 permanent counts perfect matchings](../complexity-of-the-permanent/permanent-boole-eq-card.md)

## Proof depends on

- [The 0-1 permanent counts perfect matchings](../complexity-of-the-permanent/permanent-boole-eq-card.md)

## Background

- [The permanent is #P-complete (Valiant)](../complexity-of-the-permanent/permanent-sharp-p-complete.md): Counting perfect matchings on general bipartite graphs is $\#\mathrm{P}$-complete.
- [Counting SAT is #P-complete](../counting-satisfiability-sat/count-sat-sharp-p-complete.md): $\#\mathrm{CSP}$ embeds into bipartite Holant by placing equality signatures on one side.

## Sources

- L. G. Valiant, "Holographic algorithms", *SIAM Journal on Computing* 37(5):1565–1594, 2008, Section 2, [https://doi.org/10.1137/070682575](https://doi.org/10.1137/070682575).
- J.-Y. Cai and X. Chen, *Complexity Dichotomies for Counting Problems, Volume 1: Boolean Domain*, Cambridge University Press, 2017, Chapter 1, [https://doi.org/10.1017/9781107477063](https://doi.org/10.1017/9781107477063).
