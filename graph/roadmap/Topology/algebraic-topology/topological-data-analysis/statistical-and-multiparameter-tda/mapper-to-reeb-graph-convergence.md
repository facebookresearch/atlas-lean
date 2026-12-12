# Convergence of one-dimensional topological Mapper to the Reeb graph

For a Morse-type scalar function $f \colon X \to \mathbb{R}$ and a good minimal open interval cover $\mathcal{I}$ of granularity at most $\varepsilon$, the one-dimensional topological MultiNerve Mapper approximates the Reeb graph within bottleneck distance $\varepsilon/2$ on extended persistence diagrams and within $7\varepsilon/2$ in functional distortion distance.

Let $X$ be a compact triangulable topological space, let $f \colon X \to \mathbb{R}$ be a continuous Morse-type function (with continuous sections, so its [Reeb graph](reeb-graph-and-functional-distortion-distance.md) $R_f(X)$ is a finite geometric graph with induced height $\tilde{f}$), and let $\mathcal{I} = (I_\alpha)$ be a *good open minimal interval cover* (gomic) of $f(X)$: a finite cover by open intervals with no triple intersections ($I_\alpha \cap I_\beta \cap I_\gamma = \emptyset$ for distinct indices) and no interval contained in another, of granularity (maximum interval length) at most $\varepsilon > 0$.

Define the *one-dimensional topological MultiNerve Mapper* $\overline{M}_f(X, \mathcal{I})$ as the multigraph whose vertices are the path-connected components of $f^{-1}(I_\alpha)$ and whose edges correspond to the path-connected components of pairwise intersections $f^{-1}(I_\alpha \cap I_\beta)$ (with the ordinary topological Mapper $M_f(X, \mathcal{I})$ obtained by merging parallel edges; in discrete point-cloud applications, single-linkage clustering replaces path components as in the [Mapper complex](../mapper/mapper.md)). Assigning each vertex over $I_\alpha$ the midpoint of its *proper subinterval* $\tilde{I}_\alpha = I_\alpha \setminus \bigcup_{\beta \ne \alpha} I_\beta$ (Carrière–Oudot 2018, Definition 4.1) gives an extended persistence signature $\mathrm{Dg}(\overline{M}_f(X, \mathcal{I}))$ satisfying:

1. *Extended persistence bottleneck bound (Corollary 4.6):*

$$d_B\Bigl(\mathrm{Dg}\bigl(\overline{M}_f(X, \mathcal{I})\bigr),\; \mathrm{Dg}(\tilde{f})\Bigr) \le \frac{\varepsilon}{2},$$

and the two signatures coincide once $\varepsilon$ is smaller than the minimum persistence of features of $\mathrm{Dg}(\tilde{f})$.

2. *Functional distortion convergence (Theorem 7.24):* Viewing the Mapper via its associated Reeb-graph telescope $(T_{\mathcal{I}}, f_{\mathcal{I}})$,

$$d_{\mathrm{FD}}\bigl(R_{f_{\mathcal{I}}}(T_{\mathcal{I}}),\; R_f(X)\bigr) \le \frac{7}{2}\,\varepsilon.$$

## Depends on

- [Mapper complex](../mapper/mapper.md)
- [Reeb graph and functional distortion distance](reeb-graph-and-functional-distortion-distance.md)
- [Bottleneck distance between barcodes](../persistence-modules-and-barcodes/bottleneck-dist.md)

## Proof depends on

- [Reeb graph and functional distortion distance](reeb-graph-and-functional-distortion-distance.md)
- [Isometry theorem for interleaving and bottleneck distances](../persistence-stability-and-filtrations/interleaving-distance-and-isometry-theorem.md)

## Sources

- M. Carrière and S. Oudot, [Structure and stability of the one-dimensional Mapper](https://doi.org/10.1007/s10208-017-9370-z), *Foundations of Computational Mathematics* 18 (2018), 1333–1396, Definition 4.1, Corollary 4.6, and Theorem 7.24.
- G. Carlsson, [Topology and data](https://doi.org/10.1090/S0273-0979-09-01249-X), *Bulletin of the American Mathematical Society* 46 (2009), 255–308, §3.2.
