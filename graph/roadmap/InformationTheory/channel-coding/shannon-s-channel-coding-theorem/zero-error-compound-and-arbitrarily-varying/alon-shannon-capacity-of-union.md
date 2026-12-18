# Alon superadditivity of Shannon capacity under disjoint union

There are graphs whose Shannon capacity and that of their complement are both tiny, while the disjoint union of the two has capacity at least the square root of the number of vertices, disproving additivity of Shannon capacity.

**Theorem (Alon, 1998).** For graphs $G, H$ let $G + H$ be their disjoint union and $\Theta$ the Shannon capacity. For every graph $G$ on $n$ vertices with complement $\overline{G}$, one has $\Theta(G + \overline{G}) \ge \sqrt{n}$. Alon proves that there is a constant $c$ and, for infinitely many $n$, graphs $G$ on $n$ vertices with

$$
\Theta(G) \le \exp\bigl(c\sqrt{\ln n \ln\ln n}\bigr) \quad \text{and} \quad \Theta(\overline{G}) \le \exp\bigl(c\sqrt{\ln n \ln\ln n}\bigr).
$$

Hence $\Theta(G + \overline{G})$ can exceed $\Theta(G) + \Theta(\overline{G})$ by a factor $n^{1/2 - o(1)}$, disproving Shannon's conjecture that the capacity of a disjoint union is the sum of the capacities.

## Expansion

The lower bound: in $G \boxtimes \overline{G}$ the diagonal $\{(v, v)\}$ is independent, and $G \boxtimes \overline{G}$ is an induced subgraph of $(G + \overline{G})^{\boxtimes 2}$, so $\Theta(G + \overline{G})^2 \ge n$. The upper bounds use an algebraic construction (Frankl–Wilson-type intersection graphs on sets) and Haemers-type rank bounds via polynomial spaces over a finite field, applied to both the graph and its complement.

Key unstated prerequisites needed before this node is ready for formalization:

- Strong products, disjoint unions and supermultiplicativity of $\alpha$ under strong products.
- Polynomial-space rank bounds of Haemers type for Frankl–Wilson-type graphs.

## Depends on

- [Disjoint union of finite graphs](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/disjoint-union.md)
- [Lovász's bound on the Shannon capacity](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/le-lovasz-theta-of-tendsto.md)

## Proof depends on

- [Disjoint union of finite graphs](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/disjoint-union.md)
- [Lovász's bound on the Shannon capacity](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/le-lovasz-theta-of-tendsto.md)
- [Asymptotic spectrum of graphs](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/asymptotic-spectrum.md)
- [Haemers rank bound on Shannon capacity](haemers-bound-shannon-capacity.md)

## Sources

- N. Alon, "The Shannon capacity of a union", *Combinatorica* 18(3) (1998), 301–310, [doi:10.1007/PL00009824](https://doi.org/10.1007/PL00009824) (main theorem).
