# Level-strip bounds for the integral of a weight

Let $n$ be a positive integer, let $\mu$ be a regular Borel measure on $\mathbb R^n$ that is finite on compact sets, and let $f:\mathbb R^n\to[0,\infty)$ be continuous with compact support, meaning that the closure of $\{f>0\}$ is compact. Let $k\ge1$ be an integer and $0=t_0<t_1<\cdots<t_k$ be real levels. Suppose $U_1,\ldots,U_k$ are pairwise disjoint open subsets of $\{f>0\}$, with $t_{i-1}\le f(x)\le t_i$ for every $x\in U_i$ and every $1\le i\le k$. If $\mu(\{f>0\}\setminus\bigcup_{i=1}^k U_i)=0$, then

$$
\sum_{i=1}^k t_{i-1}\mu(U_i)\le\int_{\mathbb R^n} f\,d\mu\le\sum_{i=1}^k t_i\mu(U_i).
$$

## Depends on

- [Regular measure](../radon-measures/regular.md)
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- Juha Kinnunen, Real Analysis, Department of Mathematics, Aalto University, 2026 edition, §5.2, Theorem 5.6, proof step (6), p. 128, https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=131.
