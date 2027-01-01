# Weak subsequence extraction in $W^{1,p}$

**Theorem (Kinnunen, §2.3, Theorem 2.20).** Let $n\ge 1$ be an integer, let $\Omega\subseteq\mathbb R^n$ be open, let $1<p<\infty$, and let $(u_i)_{i\ge 1}$ be a bounded sequence in the real Sobolev space $W^{1,p}(\Omega)$. For $w\in W^{1,p}(\Omega)$, write $\partial_j w$ for its weak partial derivative in coordinate $j$ and $\nabla w=(\partial_1 w,\dots,\partial_n w)$ for its weak gradient. Use the Sobolev norm

$$
\|w\|_{W^{1,p}(\Omega)}=\left(\|w\|_{L^p(\Omega)}^p+\sum_{j=1}^n\|\partial_j w\|_{L^p(\Omega)}^p\right)^{1/p}.
$$

There exist a subsequence $(u_{i_k})_{k\ge 1}$ and a function $v\in W^{1,p}(\Omega)$ such that

$$
(u_{i_k},\nabla u_{i_k})\rightharpoonup(v,\nabla v)\quad\text{in }L^p(\Omega;\mathbb R^{n+1}).
$$

Here $\rightharpoonup$ denotes weak convergence, and the product norm is the $\ell^p$ norm of the coordinate $L^p$ norms. If every $u_i$ belongs to $W^{1,p}_0(\Omega)$, the closure of the smooth compactly supported functions in Sobolev norm, then $v$ belongs to $W^{1,p}_0(\Omega)$ as well.

**Proof.** The product norm of $(u_i,\nabla u_i)$ equals the Sobolev norm of $u_i$, so the pairs are bounded. For $1<p<\infty$, every bounded sequence in $L^p(\Omega;\mathbb R^{n+1})$ has a weakly convergent subsequence (Kinnunen, §2.3, Theorem 2.13, p. 40). Apply this fact to the pairs to obtain a subsequence with weak limit $(v,G)$, where $v\in L^p(\Omega)$ and $G=(G_1,\dots,G_n)\in L^p(\Omega;\mathbb R^n)$.

Fix $1\le j\le n$ and $\varphi\in C_c^\infty(\Omega)$, the space of smooth functions compactly supported in $\Omega$. Both $\varphi$ and its classical partial derivative $\partial_j\varphi$ belong to $L^{p'}(\Omega)$, with $p'=p/(p-1)$. Testing the first coordinate against $\partial_j\varphi$ and the $j$th gradient coordinate against $\varphi$ passes the weak derivative identity to the limit:

$$
\int_\Omega v\,\partial_j\varphi\,dx
=\lim_{k\to\infty}\int_\Omega u_{i_k}\,\partial_j\varphi\,dx
=-\lim_{k\to\infty}\int_\Omega (\partial_j u_{i_k})\,\varphi\,dx
=-\int_\Omega G_j\,\varphi\,dx.
$$

Thus $G=\nabla v$ and $v\in W^{1,p}(\Omega)$. For the zero-boundary assertion, Mazur’s lemma gives finite convex combinations of tails of the paired subsequence that converge to $(v,\nabla v)$ in product norm. Their first components have the corresponding gradient combinations as weak gradients, so the first components converge to $v$ in Sobolev norm. They belong to $W^{1,p}_0(\Omega)$ by linearity, and this subspace is norm closed.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Mazur's lemma, explicit finite convex combinations](../../../../Analysis/banach-spaces/duality-and-weak-topologies/mazur-s-lemma/exists-finite-convex-combination-norm-su.md): upgrade weak convergence of the extracted pairs to norm convergence of convex combinations.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.3, Theorem 2.20 and proof, pp. 42–43](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=45); [Theorem 2.13, p. 40](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=43) for extraction in the product space and [§2.3, p. 36](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=39) for the coordinate norm.
