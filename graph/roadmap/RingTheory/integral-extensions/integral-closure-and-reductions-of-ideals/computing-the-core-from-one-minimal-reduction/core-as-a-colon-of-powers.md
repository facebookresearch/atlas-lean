# A colon formula for the core of an ideal

Let $(R,\mathfrak m)$ be a commutative Noetherian local Gorenstein ring whose residue field $k=R/\mathfrak m$ is infinite. Fix a proper ideal $I$ with positive height $g$. Write $\ell$ for the analytic spread of $I$, the Krull dimension of its special fiber ring $\bigoplus_{j\ge0} I^j/\mathfrak m I^j$.

An ideal $L\subseteq I$ is a reduction of $I$ if $I^{e+1}=LI^e$ for some integer $e\ge0$. Write $\operatorname{core}(I)$ for the intersection of all these reductions. Choose a reduction $J$ minimal under inclusion and let $r=r_J(I)$ be the least such $e$ for this $J$. All powers are ordinary ideal powers, with $I^0=R$.

Assume the following three conditions:

1. For each prime $P\supseteq I$ with $\dim R_P\le\ell-1$, the localized ideal $I_P=IR_P$ needs at most $\dim R_P$ generators over $R_P$ (condition $G_\ell$).
2. For each integer $j$ with $1\le j\le\ell-g$, the depth of the $R$-module $R/I^j$ at $\mathfrak m$ is at least $\dim(R/I)-j+1$.
3. The characteristic of $k$ is zero or strictly greater than $r-\ell+g$.

**Theorem.** For every integer $n\ge\max\{r-\ell+g,0\}$,

$$
\operatorname{core}(I)=J^{n+1}:_R I^n=\{x\in R:xI^n\subseteq J^{n+1}\}.
$$

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md) and [Gorenstein local ring](../../../local-rings/depth-and-regular-sequences/gorenstein-local-ring.md) specify the ambient ring; the infinitude and characteristic assumptions concern its [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md).
- [Height of a prime ideal](../../../local-rings/krull-dimension/height-of-prime-ideal.md) gives the heights whose infimum over $P\supseteq I$ is $g$; [The minimum number of generators over a local ring](../../../modules/nakayama-and-finite-modules/generator-number.md) applies to $I_P$ over the local ring $R_P$ in $G_\ell$.
- [Testing integral dependence over an ideal in its Rees algebra](../rees-criterion.md) describes $R[It]$, whose quotient by $\mathfrak m R[It]$ is the special fiber; [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md) gives the dimension used for $\ell$, $R_P$, and $R/I$.
- [Sum, intersection and product of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md) supplies the products defining the powers; [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) and [Depth of a module over a local ring](../../../local-rings/depth-and-regular-sequences/local-depth.md) give the quotients and the depth in condition 2.
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md) gives $R_P$ and $I_P=IR_P$ in condition 1, and [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) gives the primes $P\supseteq I$.
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) gives the characteristic of $k$ in condition 3.
- [Reduction of an ideal](../reduction.md) defines the ideals intersected in the core, and [Colon of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/colon-ideal.md) defines the right side of the formula.

## Proof depends on

- Corollary 2.3 identifies $J^{n+1}:I^n$ with $L^{j+1}:I^j$ for any other minimal reduction $L$ and sufficiently large $j$, once $n$ is in the stated range for $J$.
- Remark 4.3 gives Cohen–Macaulayness of $\operatorname{gr}_L(R)$, the adic ring defined in [The adic associated graded ring is Noetherian](../../../local-rings/adic-and-derived-completion/adic-completion/artin-rees-and-krull-intersection/noetherian-associated-graded.md); together with positive height this gives $L^{j+1}:L^j=L$, placing the colon inside every minimal reduction.
- Theorem 4.4 places the core inside $J^{t+1}:\sum_{y\in I}(J+(y))^t$ at $t=\max\{r-\ell+g,0\}$, where the characteristic assumption identifies the sum with $I^t$ and Corollary 2.3 carries the containment to every allowed $n$.

## Expansion

Formalize the equality in Polini–Ulrich, Theorem 4.5, keeping the exponent bound and characteristic condition relative to the chosen minimal reduction.

## Sources

- Claudia Polini and Bernd Ulrich, [*A formula for the core of an ideal*](https://doi.org/10.1007/s00208-004-0560-z), *Mathematische Annalen* **331** (2005), no. 3, 487–503, Zbl 1089.13005. Locators for [arXiv:math/0410340v1](https://arxiv.org/abs/math/0410340v1): core, analytic spread and reduction numbers on p. 1; $G_\ell$ and the power convention on p. 2; Corollary 2.3 on p. 4; Remark 4.3 and Theorem 4.4 on p. 9; Theorem 4.5 on p. 10 and its proof on p. 11.
- Related: [The core of an equigenerated monomial ideal in two variables](https://github.com/facebookresearch/atlas-lean/blob/04cd2f708d6b24f45d9cd9f2655d71d7b6664e77/graph/roadmap/RingTheory/integral-extensions/integral-closure-and-reductions-of-ideals/core-of-an-equigenerated-monomial-ideal-in-two-variables.md) computes the intersection explicitly for a family of monomial ideals.
