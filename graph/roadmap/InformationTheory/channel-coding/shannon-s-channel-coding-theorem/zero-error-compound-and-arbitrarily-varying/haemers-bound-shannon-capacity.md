# Haemers rank bound on Shannon capacity

The Shannon capacity of a graph is at most the rank of any matrix over any field that fits the graph, which for some graphs is strictly smaller than the Lovász theta function.

**Theorem (Haemers, 1979).** Let $G$ be a finite simple graph on vertex set $V$ (the confusability graph of a channel, so that zero-error codes are independent sets in strong powers of $G$), and let $\Theta(G) = \lim_{k \to \infty} \alpha(G^{\boxtimes k})^{1/k}$ be its Shannon capacity. Let $\mathbb{F}$ be any field and $B \in \mathbb{F}^{V \times V}$ a matrix with $B_{vv} \ne 0$ for all $v$ and $B_{uv} = 0$ whenever $u \ne v$ are non-adjacent in $G$. Then

$$
\alpha(G) \le \Theta(G) \le \operatorname{rank}_{\mathbb{F}}(B).
$$

Moreover there are graphs for which $\min_B \operatorname{rank}(B) < \vartheta(G)$, the Lovász theta function, so this rank bound improves on Lovász's bound for some graphs.

## Expansion

For an independent set $I$ of $G$, the principal submatrix $B[I, I]$ is diagonal with nonzero diagonal, so $|I| \le \operatorname{rank}(B)$. The Kronecker power $B^{\otimes k}$ fits $G^{\boxtimes k}$ and has rank $\operatorname{rank}(B)^k$, giving $\alpha(G^{\boxtimes k}) \le \operatorname{rank}(B)^k$. The separation from $\vartheta$ uses explicit graphs (complements of suitable strongly regular graphs) where a low-rank fitting matrix over a finite field is constructed.

Key unstated prerequisites needed before this node is ready for formalization:

- Strong graph product and the Shannon capacity $\Theta(G)$.
- Matrices fitting a graph and multiplicativity of rank under Kronecker products.

## Depends on

- [Lovász's bound on the Shannon capacity](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/le-lovasz-theta-of-tendsto.md)

## Proof depends on

- [Lovász's bound on the Shannon capacity](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/le-lovasz-theta-of-tendsto.md)
- [Lovász's theorem: the Shannon capacity of the pentagon](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/shannon-capacity-pentagon.md)

## Sources

- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph", *IEEE Transactions on Information Theory* 25(2) (1979), 231–232, [doi:10.1109/TIT.1979.1056027](https://doi.org/10.1109/TIT.1979.1056027) (main results).
