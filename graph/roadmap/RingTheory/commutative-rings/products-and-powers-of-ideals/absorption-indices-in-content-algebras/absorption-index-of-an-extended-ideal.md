# The absorption index of an extended ideal

All rings are commutative, with $1\ne 0$. For a ring $T$, a proper ideal $J\subsetneq T$ and an integer $n\ge 1$, call $J$ **$n$-absorbing** if the following implication holds for every $x_0,\ldots,x_n\in T$:

$$
\prod_{j=0}^n x_j\in J\quad\Longrightarrow\quad
\prod_{j\ne i}x_j\in J\quad\text{for some }0\le i\le n.
$$

Set $\omega_T(T)=0$. For a proper $J$, let $\omega_T(J)$ be the smallest positive $n$ with this property, or $\infty$ if there is no such $n$.

Let $R$ be a Prüfer domain: it is an integral domain in which each nonzero finitely generated ideal is invertible as a fractional ideal. Let $B$ be a commutative $R$-algebra with identity. For an ideal $L$ of $R$, denote its extension by $LB$. For $f\in B$, define its content to be the ideal of $R$ given by

$$ c(f)=\bigcap_{L\,\triangleleft\,R:\ f\in LB} L. $$

Assume $B$ is a **content algebra** over $R$. This means that $f\in c(f)B$ for every $f\in B$, that $c(1_B)=R$ and $c(rf)=r\,c(f)$ for $r\in R$, and that for every $f,g\in B$ there is an integer $m\ge1$ satisfying the Dedekind–Mertens identity

$$ c(f)^m c(g)=c(f)^{m-1}c(fg),\qquad c(f)^0=R. $$

For every ideal $I$ of $R$, the absorption index of its extension satisfies

$$ \omega_B(IB)=\omega_R(I). $$

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md) supplies the domain condition, here with commutative multiplication. An [Ideal of a ring](../../ideal.md) is finitely generated when it is a [Finitely generated module](../../../modules/finitely-generated-module.md) over that ring.
- For a nonzero finitely generated ideal $L$ in the Prüfer hypothesis, invertibility means $LL^{-1}=R$ in the fraction field, with the inverse described in [The inverse of a nonzero fractional ideal is its multiplication dual](../../../dedekind-domains/invertible-fractional-ideals/coe-inv-eq-mul-dual-submodule.md).
- [Extension and contraction of ideals along a ring homomorphism](../../prime-ideals-and-radicals/extension-and-contraction-of-ideals.md) defines $LB$ using the structure map $R\to B$. [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md) supplies the ideal product used in the content formula; the absorption test itself multiplies elements.

## Proof depends on

- For a content algebra, contracting $IB$ recovers $I$, so applying an absorption test to elements from $R$ gives $\omega_R(I)\le\omega_B(IB)$ in the proof of Theorem 10.
- Example 2 gives $c(fg)=c(f)c(g)$ over a Prüfer domain by cancellation in the content formula for nonzero content, converting element products in $B$ into ideal products in $R$.
- Anderson–Badawi, Corollary 6.9, as recalled by Nasehpour, gives strong $n$-absorption over a Prüfer domain: a containment $L_0\cdots L_n\subseteq I$ permits omission of one ideal factor when $I$ is $n$-absorbing, which the proof applies to the contents.

## Sources

- Peyman Nasehpour, [*On the Anderson–Badawi $\omega_{R[X]}(I[X])=\omega_R(I)$ conjecture*](https://doi.org/10.5817/AM2016-2-71), *Archivum Mathematicum (Brno)* **52** (2016), no. 2, 71–78; Zbl 1374.13007. Locators for [arXiv:1401.0459v4](https://arxiv.org/abs/1401.0459v4): element absorption, p. 1 and pp. 4–5; content and ring conventions, p. 2; Example 2, p. 3; strong absorption, Theorem 10 and its proof, p. 5.
- Related: [The two-absorbing condition on an ideal](https://github.com/facebookresearch/atlas-lean/blob/97020e9029065a0bf615a274767f7567815f1e52/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/two-absorbing-ideals/element-test.md) concerns the three-element test in a single ring, with Badawi’s nonzero-ideal convention there.
- Related: [The Dedekind–Mertens content formula](https://github.com/facebookresearch/atlas-lean/blob/683cb0605545be6abf54517c9defaa9b7e23c9c2/graph/roadmap/RingTheory/factorization-domains/dedekind-mertens-and-gaussian-polynomials/dedekind-mertens.md) gives the polynomial content identity with a degree bound, not the absorption index in a general content algebra.
