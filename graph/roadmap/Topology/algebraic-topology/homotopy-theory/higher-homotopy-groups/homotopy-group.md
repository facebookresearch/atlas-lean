# Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate

Let $X$ be a topological space, $x_0 \in X$ and $n \ge 1$. Let $I = [0,1]$ and give $I^n$ the product topology. Let $\partial I^n$ be the set of points of $I^n$ having at least one coordinate equal to $0$ or $1$. Consider continuous maps $f\colon I^n \to X$ with $f(\partial I^n) = \{x_0\}$. Two such maps $f, g$ are identified when they are homotopic relative to $\partial I^n$, that is, when there is a continuous $F\colon I^n \times I \to X$ with $F(s,0) = f(s)$, $F(s,1) = g(s)$ for all $s \in I^n$, and $F(s,t) = x_0$ for all $s \in \partial I^n$, $t \in I$.

The *$n$-th homotopy group* $\pi_n(X, x_0)$ is the set of these homotopy classes $[f]$. Its operation is $[f] + [g] = [f+g]$, where

$$(f+g)(s_1, \dots, s_n) = \begin{cases} f(2s_1, s_2, \dots, s_n), & s_1 \le \tfrac12, \\ g(2s_1 - 1, s_2, \dots, s_n), & s_1 \ge \tfrac12. \end{cases}$$

## Depends on

- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Group law on cubical homotopy classes](homotopy-group-group-structure.md)
- [Homotopy relative to a subset](homotopy-relative-subset.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Topological space](../../../topological-spaces/topological-space.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
