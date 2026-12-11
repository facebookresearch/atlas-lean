# Conditional reachability and critical DAGs of a max-linear network

For a finite directed acyclic graph $\mathcal D=(V,E)$ and a conditioning set $K\subseteq V$, a directed path factors through $K$ if some vertex other than its two endpoints belongs to $K$. The conditional reachability DAG $\mathcal D_K^*$ has an edge $j\to i$ between distinct vertices when at least one directed path from $j$ to $i$ in $\mathcal D$ does not factor through $K$.

Let $C=(c_{ij})$ assign a positive weight $c_{ij}$ to each edge $j\to i$ of $\mathcal D$ and zero weight to missing edges, including the diagonal. The separate innovation coefficients in the network are one. Write $c_{ij}^*$ for the maximum product of edge weights over paths from $j$ to $i$, with value zero when no path exists and $c_{ii}^*=1$. A directed path between distinct vertices is critical when its weight equals $c_{ij}^*$.

The critical DAG $\mathcal D_K^*(C)$ has an edge $j\to i$ between distinct vertices when $c_{ij}^*>0$ and **no** critical path from $j$ to $i$ factors through $K$. A tie is tested over all maximizing paths: even one maximizing path through $K$ removes the edge. Endpoints in $K$ do not themselves count as factoring through $K$. For $K=\varnothing$, both graphs are the ordinary reachability DAG when the positive off-diagonal support is exactly $\mathcal D$.

## Depends on

- [Kleene star max-times path-weight representation of max-linear SCMs](kleene-star-max-times-path-weights.md)

## Proof depends on

None; these are definitions.

## Sources

- C. Améndola, C. Klüppelberg, S. L. Lauritzen, and N. M. Tran, *Conditional independence in max-linear Bayesian networks*, Annals of Applied Probability 32 (2022), 1–45, [DOI:10.1214/21-AAP1670](https://doi.org/10.1214/21-AAP1670), Definitions 5.1–5.2 and the paragraph following them.
