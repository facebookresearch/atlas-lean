# Krull dimension of a scheme at a point

For a topological space $U$, its Krull dimension $\dim U$ is the supremum of the lengths of strict chains $Z_0\subsetneq\cdots\subsetneq Z_r$ of nonempty irreducible closed subsets of $U$. Here $r$ is a nonnegative integer, the chain has length $r$, and a nonempty closed set is irreducible if it is not the union of two proper closed subsets. The dimension is $-\infty$ when $U$ is empty and $+\infty$ when the lengths are unbounded.

For a scheme $X$ and a point $x\in X$, use the topology of $X$ to define

$$
\dim_x X=\min\{\dim U:U\subseteq X\text{ is open and }x\in U\}.
$$

There is at least one such neighborhood, namely $X$, and none is empty. This definition also applies to any topological space with a specified point.

## Depends on

- [Prime spectrum and residue fields of a ring](prime-spectrum-of-a-ring.md) (the topology in the affine case)

## Remarks

For an affine scheme $X=\operatorname{Spec} A$ with $x$ corresponding to a prime $\mathfrak p$ of $A$, this is a dimension of neighborhoods in the Zariski topology, not the Krull dimension of $A_{\mathfrak p}$ in general. For example, if $k$ is a field, the generic point of $\operatorname{Spec} k[t]$ corresponds to $(0)$. Every open neighborhood of that point has dimension $1$, whereas $k[t]_{(0)}=k(t)$ is a field and has dimension $0$. If $A$ is of finite type over a field and $\mathfrak p$ is maximal, the dimensions do agree.

## Sources

- The Stacks Project Authors, *The Stacks Project* (2026), Definition 5.10.1 in “Krull dimension,” <https://stacks.math.columbia.edu/tag/0055>.
- The Stacks Project Authors, *The Stacks Project* (2026), Section 10.114, “Dimension of finite type algebras over fields,” Proposition 10.114.2 and Lemmas 10.114.5–10.114.6 (the affine example and the closed-point comparison), <https://stacks.math.columbia.edu/tag/00OO>.
