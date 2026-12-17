# The prism operator of a homotopy satisfies $\partial P + P\partial = g_\# - f_\#$

Let $X$ and $Y$ be [topological spaces](../../../topological-spaces/topological-space.md) and let $f, g\colon X \to Y$ be [continuous maps](../../../topological-spaces/continuous-map.md). For a continuous map $f$, the induced chain map $f_\#\colon C_n(X) \to C_n(Y)$ on [singular chains](../singular-chain-complex-functor.md) sends a [singular $n$-simplex](../singular-chain-complex-functor.md) $\sigma\colon \Delta^n \to X$ to $f_\#(\sigma) = f \circ \sigma$, extended linearly.

Given a [homotopy](../../homotopy-theory/homotopy.md) $F\colon X \times I \to Y$ from $f$ to $g$ and a singular simplex $\sigma\colon \Delta^n \to X$, with $\Delta^n$ the [standard simplex](../../../../Analysis/convex-analysis-and-variations/convexity-constrained-optimization-and-stability/simplex.md) on $n+1$ points, write $\Delta^n \times \{0\} = [v_0, \dots, v_n]$ and $\Delta^n \times \{1\} = [w_0, \dots, w_n]$. For every $n \ge 0$, the prism operator $P\colon C_n(X) \to C_{n+1}(Y)$ is defined on a singular simplex $\sigma$ by

$$
P(\sigma) = \sum_i (-1)^i F \circ (\sigma \times \mathrm{id}_I)|_{[v_0, \dots, v_i, w_i, \dots, w_n]},
$$

extended linearly to chains. The prism operators satisfy

$$
\partial P + P\partial = g_\# - f_\#.
$$

## Depends on

- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Topological space](../../../topological-spaces/topological-space.md)
- [Homotopy of continuous maps](../../homotopy-theory/homotopy.md)
- [Standard simplex](../../../../Analysis/convex-analysis-and-variations/convexity-constrained-optimization-and-stability/simplex.md)

## Expansion

- Define the simplex $[w_0, \dots, w_m]$ spanned by affinely independent points $w_0, \dots, w_m$ of a Euclidean space, as their convex hull with that vertex order, and the vertices $v_0, \dots, v_n$ of $\Delta^n$ as the standard basis vectors (Hatcher, §2.1, pp. 103–105).

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Section 2.1, pp. 110-111 (chain maps $f_\#$ induced by continuous maps) and pp. 111-113 (prism operators and the relation $\partial P = g_\# - f_\# - P\partial$).
