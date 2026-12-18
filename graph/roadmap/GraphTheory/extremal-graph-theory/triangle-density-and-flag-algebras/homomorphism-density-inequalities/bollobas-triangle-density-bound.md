# Bollobás's piecewise-linear bound for triangle density

Let $G$ be a finite simple graph with at least one vertex. Write $x=t(K_2;G)$ and $y=t(K_3;G)$ for its edge and triangle homomorphism densities, where $K_j$ is the complete graph on $j$ vertices. Put $g(x)=2x^2-x$ and $s_t=1-1/t$ for integers $t\ge 1$. For $s_t\le x\le s_{t+1}$, Bollobás's bound is

$$
y\ge L(x),\qquad L(x)=\frac{3t^2-t-2}{t(t+1)}\,x-\frac{2(t-1)}{t+1}.
$$

On each such interval $L$ is the straight line joining $(s_t,g(s_t))$ to $(s_{t+1},g(s_{t+1}))$. These intervals define $L$ on $[0,1)$.

## Remarks

Which edge densities admit a graph attaining [Goodman's bound](../goodman-ordered-triangles.md) $y=g(x)$? Exactly the values $s_n$ for $n\ge 1$. The strictly convex quadratic $g$ lies strictly below its chord in the interior of each interval. At $s_n$ the complete graph $K_n$ realizes both $x=s_n$ and $y=g(s_n)$. This is an existence statement at each specified density, not a claim that every graph of that density attains equality.

Equality with $L$ is different. For example, one edge and one isolated vertex give $x=2/9$ and $y=0=L(2/9)$, in the interior of the first interval. The reduction to undecidability uses the zeros of $y-g(x)$, not the zeros of $y-L(x)$.

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors-and-width-parameters/graph-minors/fin-graph.md)
- [Homomorphism density](../../../random-graphs/graph-limits/hom-density.md)

## Proof depends on

- [Homomorphism density counts homomorphisms](../../../random-graphs/graph-limits/hom-density-adj-weight.md)

## Sources

- H. Hatami and S. Norine, “Undecidability of linear inequalities in graph homomorphism densities”, *J. Amer. Math. Soc.* 24 (2011), 547–565, [doi:10.1090/S0894-0347-2010-00687-X](https://doi.org/10.1090/S0894-0347-2010-00687-X). [arXiv:1005.2382v3](https://arxiv.org/abs/1005.2382v3), §5, p. 12: Theorem 5.2 (Bollobás), formula (5.3), and the complete-graph equality examples immediately following it; §2, p. 3 for the normalization.
- B. Bollobás, “Relations between sets of complete subgraphs”, *Proceedings of the Fifth British Combinatorial Conference*, Congressus Numerantium XV (1976), 79–84, cited as [Bol76] in Theorem 5.2.
