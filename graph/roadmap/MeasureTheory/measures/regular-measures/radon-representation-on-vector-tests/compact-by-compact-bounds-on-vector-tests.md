# Compact-by-compact bounds on vector tests

For positive integers $n,m$, write $C_c(\mathbb R^n;\mathbb R^m)$ for the real vector space of continuous maps $g$ whose support $\operatorname{supp}g=\overline{\{x:g(x)\ne0\}}$ is compact. Use the Euclidean norm $|g(x)|$ and put $\|g\|_\infty=\sup_x |g(x)|$.

A real linear functional $L:C_c(\mathbb R^n;\mathbb R^m)\to\mathbb R$ is **locally bounded** if, for every compact $K\subseteq\mathbb R^n$,

$$
 \sup\{|L(g)|:g\in C_c(\mathbb R^n;\mathbb R^m),\ \|g\|_\infty\le1,\ \operatorname{supp}g\subseteq K\}<\infty.
$$

The bound may depend on $K$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [Extended supremum norm on a set](../../../../Analysis/sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/sup-norm-on.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§5.2, p. 123](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=126) (test space and closed support), [p. 124, local bound and (5.7)](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=127).
