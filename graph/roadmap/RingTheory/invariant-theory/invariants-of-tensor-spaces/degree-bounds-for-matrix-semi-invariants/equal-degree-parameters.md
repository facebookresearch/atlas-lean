# Equal-degree parameters for the left–right invariant ring

Let $K$ be an algebraically closed field of characteristic zero and let $n\ge2$ and $m\ge1$ be integers. On $m$ matrices $X_i$ of size $n\times n$ use the action $X_i\mapsto AX_iB^{-1}$ of pairs $A,B\in\mathrm{SL}_n(K)$. Let $R(n,m)$ be the invariant ring of polynomials over $K$ in the matrix entries, graded by total degree, and let $r$ be its Krull dimension.

There exist $r$ homogeneous invariants $f_1,\ldots,f_r$, each of degree $n(n-1)$, which are algebraically independent over $K$ and for which $R(n,m)$ is finitely generated as a module over $K[f_1,\ldots,f_r]$.

## Depends on

- [Least generating degree for matrix semi-invariants](least-generating-degree.md), for the invariant ring and its grading.
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md)
- [Algebraically independent family](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md), in the commutative algebra sense of the remarks.
- [Finitely generated module](../../../modules/finitely-generated-module.md)

## Proof depends on

- [Block determinants detecting the null cone of the left–right action](block-determinants-and-the-null-cone.md), at block size $n-1$.
- [Noether normalization for nonzero finite-type commutative algebras over a field](../../../integral-extensions/noether-normalization.md), for the underlying finiteness statement, not the prescribed degree.

## Expansion

Pass from the degree-$n(n-1)$ equations cutting out the null cone to a homogeneous normalization in that same degree. Account for the choice of $r$ algebraically independent forms and module finiteness. Ordinary Noether normalization alone does not specify their degrees.

## Sources

- Harm Derksen and Visu Makam, [*Polynomial degree bounds for matrix semi-invariants*](https://doi.org/10.1016/j.aim.2017.01.018), *Advances in Mathematics* **310** (2017), 44–63, [journal copy on Derksen’s website](https://hderksen.sites.northeastern.edu/files/2020/12/A.I.a.54.pdf), §1.1, p. 45; Theorem 1.8, p. 47; §3, pp. 52–53, for the parameter convention and Corollary 3.3 with its proof over an algebraically closed field.
- Harm Derksen and Visu Makam, [*Polynomial degree bounds for matrix semi-invariants*](https://arxiv.org/pdf/1512.03393v1), arXiv:1512.03393v1 (10 December 2015), §3, Corollary 3.3, p. 7. The published version explicitly requires algebraic closedness here.
