# A uniform degree bound for nullcones characterizes finite groups in positive characteristic

Let $k$ be an algebraically closed field of characteristic $p>0$, and let $G$ be a linear algebraic group over $k$. For a finite-dimensional rational $G$-module $V$, its polynomial functions form the graded ring $k[V]=\operatorname{Sym}_k(V^*)$, with action $(g\cdot f)(v)=f(g^{-1}v)$. Write $k[V]^G$ for the invariant polynomials. The **nullcone** $\mathcal N_{G,V}$ consists of the vectors in $V$ where all homogeneous invariants of positive degree vanish.

Define $\sigma(G,V)$ to be the least integer $d\ge 0$ with the following property: for each $v\in V\setminus\mathcal N_{G,V}$ there is a homogeneous $f\in k[V]^G$ such that $1\le\deg f\le d$ and $f(v)\ne0$. The polynomial may depend on $v$; the vectors being tested need not be fixed by $G$. With $k$ and $G$ held fixed, set

$$
\sigma(G)=\sup_{V}\sigma(G,V),
$$

where $V$ runs over all finite-dimensional rational $G$-modules and an unbounded supremum is $\infty$. Then

$$
\sigma(G)<\infty\quad\Longleftrightarrow\quad G\text{ is finite}.
$$

## Depends on

- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) specifies the underlying spaces of the rational representations in the supremum (Elmer–Kohls, v1, pp. 1–2).
- [Algebraically closed field](../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md) is the hypothesis on the base field $k$.
- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) gives the hypothesis that $k$ has characteristic $p>0$.
- [The symmetric algebra of a semimodule](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md) defines the graded ring $k[V]=\operatorname{Sym}_k(V^*)$ of polynomial functions.
- [Fixed points of an action](../../../GroupTheory/permutation-groups/group-actions/fixed-points-of-an-action.md) defines $k[V]^G$ as the fixed points of $G$ on $k[V]$ under the action $(g\cdot f)(v)=f(g^{-1}v)$ (v1, p. 1).

## Proof depends on

- With [Index of a subgroup](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md) giving the finite number $[G:G^0]$ of cosets of the identity component, Proposition 4.1 (v1, p. 8) gives $\sigma(G^0)\le\sigma(G)\le[G:G^0]\sigma(G^0)$; for finite $G$, the component is trivial and linear functions suffice for that component.
- Proposition 4.2 (v1, pp. 8–9) gives $\sigma(G)=\infty$ when $G$ contains a nontrivial torus.
- Corollary 4.3 (v1, p. 9) uses this torus obstruction and the component comparison to conclude that finite $\sigma(G)$ forces $G^0$ to be unipotent.
- Corollary 3.7 (v1, p. 8) gives unbounded detecting degrees already on the [Fixed points of an action](../../../GroupTheory/permutation-groups/group-actions/fixed-points-of-an-action.md) outside the nullcone for an infinite connected unipotent group in positive characteristic, ruling out an infinite unipotent $G^0$ by the lower bound in Proposition 4.1 (proof of Theorem 1.5, v1, p. 9).

## Expansion

Formalize Theorem 1.5 with the degree bound uniform over representations and the nonvanishing test on the complement of each nullcone.

## Related results

- [The Sylow order is the degree bound for separating fixed vectors from zero](https://github.com/facebookresearch/atlas-lean/blob/3b9d66519982297e7cab1e64e594d566db172627/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/separating-fixed-vectors-from-zero/sylow-degree-bound.md) concerns the fixed-vector bound for finite groups in Elmer and Kohls's 2014 paper, not the bound on the whole complement of the nullcone.

## Sources

- Jonathan Elmer and Martin Kohls, [*Zero-separating invariants for linear algebraic groups*](https://doi.org/10.1017/S0013091515000322), *Proceedings of the Edinburgh Mathematical Society* (2) **59** (2016), no. 4, 911–924. Locators for [arXiv:1402.6608v1](https://arxiv.org/abs/1402.6608v1): polynomial action, grading and nullcone, p. 1; definition of the $\sigma$-number and Theorem 1.5, p. 2; Corollary 3.7 and Propositions 4.1–4.2, pp. 8–9; Corollary 4.3 and conclusion of the proof of Theorem 1.5, p. 9. Proposition 4.1 recalls Corollary 3.13 from the authors' earlier paper.
