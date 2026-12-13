# Symbolic-to-ordinary containment for coordinate simplex ideals

Let $K$ be any field and let $1\le c\le n$ be integers. In the ring $S=K[x_0,\ldots,x_n]$, put $P_J=(x_j:j\in J)$ for each $c$-element subset $J$ of $\{0,\ldots,n\}$. The homogeneous ideal

$$
I=\bigcap_{|J|=c}P_J
$$

defines the union of the codimension-$c$ coordinate faces in $\mathbb P^n_K$. For positive integers $m,r$, its symbolic power is $I^{(m)}=\bigcap_{|J|=c}P_J^m$, whereas $I^r$ is the product of $r$ copies of $I$.

Write $m=kc-p$, with $k\ge1$ and $0\le p<c$. Then

$$
I^{(m)}\subseteq I^r\qquad\Longleftrightarrow\qquad r(n-c+2)\le (n+1)k-p.
$$

## Depends on

- [Ideal of a ring](../../ideal.md) gives the meaning of the ideals spanned by the indicated variables; each intersection is over all index sets of size $c$.
- In [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/b-zout-s-theorem/proj-space.md), the coordinates indexed by $J$ vanish on the face defined by $P_J$, in the sense of the [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/b-zout-s-theorem/vanishing-set.md).
- Definition 2.1 contracts ordinary powers from localizations at the associated primes of $S/I$; [Saturation of a submodule at a submonoid](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localized-at.md) describes this contraction with the elements outside each coordinate prime inverted.

## Proof depends on

- Lemma 2.4 gives generators of $I$ by taking products of $n-c+2$ distinct variables, so their exponent vectors are fixed by the operation in [Squarefree Exponent](../../../../Algebra/polynomials/multilinearization-of-multivariate-polynomials/squarefree-exponent.md).
- Proposition 2.5 uses the exponent-vector description of monomials in [Monomial order](../../../ideals-and-constructions/gr-bner-bases/monomial-order.md): $x^a$ belongs to $I^{(m)}$ precisely when every choice of $c$ coordinates of $a$ has sum at least $m$.
- Proposition 2.6 describes the minimal monomial generators of $I^r$: their exponents are exactly the vectors $a\in\mathbb N^{n+1}$ with $\sum_{i=0}^{n}a_i=r(n-c+2)$ and $a_i\le r$ for every $i$.

## Expansion

Formalize the two implications in Theorem A of Lampa-Baczyńska and Malara with the fixed-codimension coordinate ideals above.

## Related

- [Waldschmidt constant and resurgences of independent points](https://github.com/facebookresearch/atlas-lean/blob/33bae7baece25c813e3697fc9deac6e471d2bf81/graph/roadmap/RingTheory/ideals-and-constructions/ideals-of-points-and-standard-monomials/symbolic-powers-of-independent-projective-points/waldschmidt-constant-and-resurgences.md) computes asymptotic invariants for point ideals rather than testing an individual containment.
- [Resurgence of the point ideal of a hyperplane star configuration](https://github.com/facebookresearch/atlas-lean/blob/5c13ef6a6ebf336450f810bb4f7080f5c64d85b2/graph/roadmap/RingTheory/ideals-and-constructions/ideals-of-points-and-standard-monomials/resurgence-of-star-configurations-of-points/resurgence-of-the-point-ideal.md) gives the Bocci–Harbourne resurgence for points obtained from general hyperplanes.

## Sources

- Magdalena Lampa-Baczyńska and Grzegorz Malara, [*On the containment hierarchy for simplicial ideals*](https://doi.org/10.1016/j.jpaa.2015.05.022), *Journal of Pure and Applied Algebra* **219** (2015), no. 12, 5402–5412. Locators for [arXiv:1408.2472v2](https://arxiv.org/abs/1408.2472v2): the coordinate arrangement, pp. 1 and 3–4; Theorem A, p. 2; Definition 2.1, p. 3; Lemma 2.4 and Propositions 2.5–2.6, pp. 4–6; proof of Theorem A, pp. 11–12.
