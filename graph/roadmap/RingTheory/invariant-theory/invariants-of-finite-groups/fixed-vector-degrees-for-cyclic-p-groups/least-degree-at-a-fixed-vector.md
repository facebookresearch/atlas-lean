# Least invariant degree at a fixed vector of a cyclic p-group

Let $F$ be algebraically closed of characteristic $p>0$ and let $G=C_{p^r}$, with $r\ge 1$ and generator $\sigma$. On a finite-dimensional $FG$-module $V$, write $V^G$ for the fixed subspace. The coordinate ring $F[V]=\operatorname{Sym}_F(V^*)$ carries the action $(g\cdot f)(w)=f(g^{-1}w)$. For $0\ne v\in V^G$, let $\epsilon(G,v)$ be the least positive degree of a homogeneous polynomial $f\in F[V]^G$ with $f(v)\ne0$. Let $\delta(G,V)$ be the supremum of these least degrees over the nonzero vectors of $V^G$.

Write $V=\bigoplus_{j=1}^k V_{n_j}$ in indecomposable blocks of sizes $1\le n_j\le p^r$. In the basis $e_{1,j},\ldots,e_{n_j,j}$ of block $j$, the **inverse** generator sends $e_{i,j}$ to $e_{i,j}+e_{i+1,j}$ for $i<n_j$ and fixes $e_{n_j,j}$. Thus a nonzero fixed vector has the form $v=\sum_j c_j e_{n_j,j}$. Its support is $J=\{j:c_j\ne0\}$. On the dual coordinates the generator fixes $x_{1,j}$ and sends $x_{i,j}$ to $x_{i,j}+x_{i-1,j}$ for $i>1$; $x_{n_j,j}$ is the terminal coordinate of its block.

Let $s$ be the largest integer in $\{0,\ldots,r\}$ for which $p^{s-1}<n_j$ for every $j\in J$. Then

$$
\epsilon(G,v)=p^s.
$$

Equivalently, this is the least power in $1,p,\ldots,p^r$ that is at least $\min_{j\in J}n_j$. The pointwise formula does not require faithfulness. If $V$ **is faithful**, then $\delta(G,V)=p^r$.

## Depends on

- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) and [Jordan block](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md) describe the generator and the unipotent blocks, written here in the inverse-generator basis convention of Kohls–Sezer (v1, p. 2).
- [Fixed points of an action](../../../../GroupTheory/permutation-groups/group-actions/fixed-points-of-an-action.md) gives the condition defining $V^G$, while [Faithful action](../../../../GroupTheory/permutation-groups/group-actions/faithful-action.md) means that only the identity acts as the identity transformation on all of $V$.
- [The fixed subring of a group action](../fixed-subring.md) for the action on $F[V]$ specifies which homogeneous polynomials enter the minimum in $\epsilon(G,v)$ (v1, p. 1).
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md) and [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) give the hypotheses on $F$.
- [The symmetric algebra of a semimodule](../../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md) defines the coordinate ring $F[V]=\operatorname{Sym}_F(V^*)$.
- [Indecomposable modules](../../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-indecomposable.md) gives the blocks of the decomposition of $V$.

## Proof depends on

- A homogeneous invariant nonzero at $v$ must contain a monomial involving only the terminal dual coordinates $x_{n_j,j}$ for $j\in J$; since $n_j>p^{s-1}$ on $J$, Lemma 3 (v1, pp. 2–3) makes all its exponents divisible by $p^s$, giving the lower bound in positive degree.
- In the proof of Theorem 4 (v1, p. 4), an active block of smallest size has a terminal coordinate whose [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md) under $G$ has $p^s$ elements; their product is invariant because $G$ permutes the factors, and at $v$ its value is $c_j^{p^s}\ne0$ for that block $j$.
- The same proof takes a block of size greater than $p^{r-1}$ in a faithful module: its fixed basis vector attains $p^r$, and the pointwise formula bounds all the other fixed-vector degrees by $p^r$.

## Expansion

Formalize the pointwise minimum from the support of the fixed vector and its consequence for a faithful module.

## Sources

- Martin Kohls and Müfit Sezer, [*Degree of reductivity of a modular representation*](https://doi.org/10.1142/S0219199716500231), *Communications in Contemporary Mathematics* **19** (2017), no. 3, article 1650023. Locators for [arXiv:1406.6299v1](https://arxiv.org/abs/1406.6299v1): definitions of $\epsilon$ and $\delta$, p. 1; block and dual-coordinate conventions, p. 2; Lemma 3, pp. 2–3; Theorem 4 and its proof, p. 4.
- Related work: Jonathan Elmer and Martin Kohls, *Zero-separating invariants for finite groups*, *Journal of Algebra* **411** (2014), 92–113, Theorem 1.1, concerns the supremum over modules rather than the least degree at an individual fixed vector.
