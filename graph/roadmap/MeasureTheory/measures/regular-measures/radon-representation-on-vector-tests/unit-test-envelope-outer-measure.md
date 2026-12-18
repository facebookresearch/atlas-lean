# Outer measure from open-set unit tests

Let $n,m$ be positive integers and let $L$ be a locally bounded real linear functional on $C_c(\mathbb R^n;\mathbb R^m)$, the space of compactly supported continuous maps from $\mathbb R^n$ to $\mathbb R^m$. Write $\operatorname{supp}g$ for the closure of the set where $g$ is nonzero and $\|g\|_\infty$ for the supremum of its pointwise Euclidean norm. For an open set $U\subseteq\mathbb R^n$, write

$$
V(U)=\sup\{L(g):g\in C_c(\mathbb R^n;\mathbb R^m),\ \|g\|_\infty\le 1,\ \operatorname{supp}g\subseteq U\},
$$

allowing the value $+\infty$. The open-set unit-test envelope of $L$ is the outer measure $\mu^*$ given, for each $A\subseteq\mathbb R^n$, by

$$
\mu^*(A)=\inf\{V(U):A\subseteq U\subseteq\mathbb R^n,\ U\text{ open}\}.
$$

Here an outer measure is a set function with values in $[0,+\infty]$ that vanishes on the empty set, is monotone under inclusion, and is countably subadditive.

## Depends on

- [Compact-by-compact bounds on vector tests](compact-by-compact-bounds-on-vector-tests.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Smooth partitions of unity subordinate to a finite open cover](../../../../Analysis/distributions/test-function-partition-of-unity.md)

## Sources

- Juha Kinnunen, Real Analysis, Aalto University, 2026 PDF (https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=127), §5.2, Theorem 5.6, proof steps (1–2), pp. 124–125.
