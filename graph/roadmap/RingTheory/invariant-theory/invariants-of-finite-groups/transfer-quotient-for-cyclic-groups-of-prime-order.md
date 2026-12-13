# The transfer quotient for a cyclic group of prime order

Let $K$ be an algebraically closed field of characteristic $p>0$ and let $G=\langle\sigma\rangle$ have order $p$. Let the finite-dimensional representation $V$ be a direct sum of $\ell\ge1$ indecomposable $G$-modules of dimensions $n_1,\ldots,n_\ell$, with $2\le n_j\le p$ for every $j$. In particular, no summand is trivial.

In the coordinate ring $A=K[V]=\operatorname{Sym}(V^*)$, choose variables $x_{i,j}$ for $1\le i\le n_j$ in block $j$, with

$$
\sigma(x_{1,j})=x_{1,j},\qquad \sigma(x_{i,j})=x_{i,j}+x_{i-1,j}\quad (2\le i\le n_j).
$$

Let $R=A^G$. For $f\in A$ write

$$
\operatorname{Tr}(f)=\sum_{s=0}^{p-1}\sigma^s(f),\qquad N(f)=\prod_{s=0}^{p-1}\sigma^s(f),
$$

and let $J=\operatorname{Tr}(A)\subseteq R$ be the transfer ideal.

The ring $R/J$ is Cohen–Macaulay. A homogeneous system of parameters for it consists of the $\ell$ classes

$$
N(x_{n_1,1})+J,\quad\ldots,\quad N(x_{n_\ell,\ell})+J.
$$

That is, these homogeneous classes are algebraically independent over $K$, and $R/J$ is module-finite over the subalgebra they generate. The depth of the **ideal** $J$ as an $R$-module, measured at the homogeneous maximal ideal $R_+=\bigoplus_{d>0}R_d$, is $\ell+1$.

## Depends on

- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/jordan-block.md) at eigenvalue $1$ gives the block convention on coordinate functions in §4 (v1, p. 6).
- [The fixed subring of a group action](fixed-subring.md), [The relative trace has ideal image in the fixed subring](relative-trace.md) for the identity subgroup, and [The product of all translates lies in the fixed subring](invariance-of-the-group-norm.md) specify $R$, $J$ and the norms.
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md) gives the quotient by $J$ itself; the graded parameter convention in §2 (v1, p. 2) uses module-finiteness as in [Noether normalization for nonzero finite-type commutative algebras over a field](../../integral-extensions/noether-normalization.md).
- [Depth is the length of a maximal regular sequence](../../local-rings/depth-and-regular-sequences/depth-via-regular-sequences.md) and [Cohen–Macaulay local ring](../../local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md) give the depth and dimension conventions at the homogeneous maximal ideal (§2, v1, p. 2).

## Proof depends on

- The fixed-space description of the transfer zero set recalled in §4 (v1, p. 6) gives $\dim(R/J)=\dim_K V^G=\ell$.
- The norm decomposition in §4 (v1, pp. 6–7) uses monicity in the last variable of each block to control the remainders modulo earlier norms, proving that the classes form a [Regular sequence on a module](../../local-rings/regular-sequence.md) for $R/J$.
- The Ellingsrud–Skjelbred depth formula recalled on p. 6 gives $\operatorname{depth}R=\min\{\ell+2,\dim_K V\}>\ell$, so Lemma 2(a)(ii) (v1, pp. 2–3) applies to $0\to J\to R\to R/J\to0$.

## Expansion

Formalize Theorem 11 with the terminal-coordinate norms as parameters and the depth computed for the transfer ideal.

## Sources

- Martin Kohls and Müfit Sezer, [*On Cohen-Macaulayness and depth of ideals in invariant rings*](https://doi.org/10.1016/j.jpaa.2015.10.014), *Journal of Pure and Applied Algebra* **220** (2016), no. 5, 2029–2037. Locators for [arXiv:1501.03126v1](https://arxiv.org/abs/1501.03126v1): induced action, p. 1; §2, graded depth, parameters and Lemma 2, pp. 2–3; §4, cyclic block coordinates, norms and transfer, p. 6; Theorem 11 and proof, p. 7.
