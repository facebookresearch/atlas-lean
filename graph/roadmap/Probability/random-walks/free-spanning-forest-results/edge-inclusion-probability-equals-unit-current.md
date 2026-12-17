# Edge-inclusion probability equals the unit current through the edge

Let $G$ be a finite connected undirected multigraph with positive conductances $c(e)$, and draw $T_G$ from its [weighted spanning-tree law](weighted-spanning-tree-law.md). Fix a nonloop edge $e$ with endpoints $u\ne v$ and orient it from $u$ to $v$. Let $L$ be the weighted [Laplacian](../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/laplacian.md) of $G$, in which every edge, parallel ones included, counts with its own conductance. Let $\varphi$ be any potential with $L\varphi=\delta_u-\delta_v$, and let $i$ be its [current](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/current-of.md), $i(f)=c(f)\bigl(\varphi(f^-)-\varphi(f^+)\bigr)$, the unit current from $u$ to $v$. Then

$$
\mathbb P(e\in T_G)=i(e).
$$

The event concerns the edge $e$ itself, and $i(e)$ is the current carried by $e$ alone; edges parallel to $e$ carry their own currents.

## Depends on

- [Weighted spanning-tree law on a finite network](weighted-spanning-tree-law.md)
- [Weighted Laplacian of a multigraph](../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Current of a potential](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/current-of.md)

## Proof depends on

None.

## Expansion

Lyons and Peres obtain this identity in two moves, inside their proof of Kirchhoff's effective resistance formula (Lyons and Peres, 2020, §4.2, p. 105). First, Wilson's method run with root $v$ and started at $u$ gives $\mathbb P(e\in T_G)$ as the probability that the network random walk from $u$, which leaves a vertex along each incident edge with probability proportional to that edge's conductance, arrives at $v$ for the first time through $e$ (stated without proof in Lyons and Peres, 2020, §4.2, proof of Kirchhoff's Effective Resistance Formula, p. 105, using Theorem 4.1, p. 97). Second, the multigraph form of their interpretation of current as edge crossings gives $i(e)$ as the expected number of traversals of $e$ from $u$ to $v$, less the expected number from $v$ to $u$, by that walk stopped on reaching $v$ (stated without proof in Lyons and Peres, 2020, §2.2, p. 26). The stopped walk traverses $e$ from $u$ to $v$ at most once and never from $v$ to $u$ (stated without proof in Lyons and Peres, 2020, §4.2, p. 105), so this expectation is the probability from the first move. Wilson's method and the edge-crossing interpretation are not yet pages, so this page stays planned.

## Sources

- R. Lyons and Y. Peres, [*Probability on Trees and Networks*](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf), version of 8 November 2020 (SHA-256 3ba07bc0fb0397dc256610b328c869983d7ab4f709c78952d86646e25a15d043), read; published by Cambridge University Press, 2016; §4.2, p. 105, Kirchhoff's Effective Resistance Formula and its proof, with §4.1, p. 97, Theorem 4.1 and the loop erasure of a multigraph path, and §2.2, pp. 25–26, Proposition 2.2 and its multigraph form.
