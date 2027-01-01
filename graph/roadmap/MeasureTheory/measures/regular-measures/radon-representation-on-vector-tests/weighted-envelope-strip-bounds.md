# Level-strip bounds for the weighted envelope

Let $n,m$ be positive integers, let $L:C_c(\mathbb R^n;\mathbb R^m)\to\mathbb R$ be real linear and locally bounded, and let $\mu$ be its Radon variation measure obtained from unit tests supported in open sets. Here $C_c$ denotes continuous functions with compact support, the support being the closure of the nonzero set. For a nonnegative scalar weight $w\in C_c(\mathbb R^n;\mathbb R)$ write $\nu(w)=\sup\{|L(g)|:g\in C_c(\mathbb R^n;\mathbb R^m),\ |g(x)|\le w(x)\text{ for all }x\in\mathbb R^n\}$, with $|g(x)|$ the Euclidean norm. Assume that $\nu$ is additive, monotone for the pointwise order, and homogeneous for nonnegative scalars on these weights.

Fix a nonnegative weight $f$, put $M=\sup_{x\in\mathbb R^n}f(x)$, and let $\varepsilon>0$, $k\ge1$ be an integer, and $0=t_0<t_1<\cdots<t_k$ be real levels. For $1\le i\le k$, let $U_i$ be pairwise disjoint open subsets of $\{f>0\}$ on which $t_{i-1}\le f\le t_i$. Let $h_i\in C_c(\mathbb R^n;\mathbb R)$ satisfy $0\le h_i\le1$, $\operatorname{supp}h_i\subset U_i$, and $\nu(h_i)\ge\mu(U_i)-\varepsilon/k$. If $\mu(\{x:f(x)(1-\sum_{i=1}^k h_i(x))>0\})\le\varepsilon$, then

$$
\sum_{i=1}^k t_{i-1}\mu(U_i)-t_k\varepsilon\le\nu(f)\le\sum_{i=1}^k t_i\mu(U_i)+M\varepsilon.
$$

## Depends on

- [Compact-by-compact bounds on vector tests](compact-by-compact-bounds-on-vector-tests.md)
- [Variation measure from unit tests on open sets](variation-from-unit-tests-on-open-sets.md)
- [Regular measure](../radon-measures/regular.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

None.

## Sources

- Juha Kinnunen, Real Analysis, Department of Mathematics, Aalto University, 2026 edition, §5.2, Theorem 5.6, proof step (6), p. 128, https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=131.
