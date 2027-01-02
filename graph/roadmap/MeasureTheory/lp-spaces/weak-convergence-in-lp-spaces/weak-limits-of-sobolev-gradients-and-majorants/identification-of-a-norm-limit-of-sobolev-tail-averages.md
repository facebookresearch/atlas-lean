# Identification of a norm limit of Sobolev tail averages

**Lemma (Kinnunen, §2.3, proof of Theorem 2.24(1)).** Let $n\ge 1$ be an integer, let $\Omega\subseteq\mathbb R^n$ be open, and let $1<p<\infty$. Let $(u_i)_{i\ge 1}$ be a bounded sequence in the real Sobolev space $W^{1,p}(\Omega)$, and let $u:\Omega\to\mathbb R$ satisfy $u_i(x)\to u(x)$ for Lebesgue-almost every $x\in\Omega$. Let $(u_{i_j})_{j\ge 1}$ be a subsequence. For each $k\ge 1$, choose an integer $m_k\ge k$ and coefficients $a_{k,j}\ge 0$ for $k\le j\le m_k$ with $\sum_{j=k}^{m_k}a_{k,j}=1$. If, for some $v\in L^p(\Omega)$,

$$
h_k=\sum_{j=k}^{m_k}a_{k,j}u_{i_j}\longrightarrow v\quad\text{in }L^p(\Omega),
$$

then $v=u$ almost everywhere in $\Omega$.

**Proof.** At each point $x$ where $u_i(x)\to u(x)$, all sufficiently late terms $u_{i_j}(x)$ lie within any prescribed positive distance of $u(x)$. A convex combination of those terms stays within the same distance. Since the first possible index in $h_k$ is $k$, the full sequence $h_k(x)$ tends to $u(x)$ at such points. On the other hand, norm convergence in $L^p(\Omega)$ gives a subsequence of $(h_k)$ converging to $v$ almost everywhere. The two pointwise limits agree almost everywhere.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.3, proof of Theorem 2.24(1), p. 46](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=49), the identification of the first component using convex combinations of tails.

## Related topics

- [Identification of weak and almost-everywhere limits in $L^p$](../identifying-weak-and-almost-everywhere-limits.md)
