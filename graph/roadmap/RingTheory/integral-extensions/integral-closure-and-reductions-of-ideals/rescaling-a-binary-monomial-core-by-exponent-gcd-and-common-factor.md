# Rescaling a binary monomial core by exponent gcd and common factor

Let $K$ be an infinite field and $R=K[x,y]$. Fix a monomial $\mu=x^a y^b$ with integers $a,b\ge 0$, integers $n\ge 1$ and $s\ge 0$, and integers $0 < k_1 < \cdots < k_s < n$. Set

$$
B=(x^n,y^n)+(x^{n-k_i}y^{k_i}:1\le i\le s),\qquad I=\mu B,\qquad
\delta=\gcd(n,k_1,\ldots,k_s).
$$

Thus $n$ is the common degree **before** multiplication by $\mu$. For any ideal $A$ of $R$, its core is the intersection of all ideals $J\subseteq A$ such that $A^{r+1}=JA^r$ for some integer $r\ge 0$. All powers are ordinary ideal powers, with $A^0=R$. Then

$$
\operatorname{core}(I)=\mu\,(x^\delta,y^\delta)^{2n/\delta-1}.
$$

The factor $\mu$ multiplies the ideal power just once. If the list is empty, $\delta=n$ and the right side is $\mu(x^n,y^n)$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md) and [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), adjoining $x$ and $y$ successively.
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md) and [Monomial ideals in a polynomial ring](../../ideals-and-constructions/gr-bner-bases/monomial-ideals/monomial-ideal.md) for $B$ and its common factor in $I$.
- [Reduction of an ideal](reduction.md) for the family intersected in the core, and [Sum, intersection and product of two ideals](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md) for the ideal operations.
- [The greatest common divisor generates the two-element ideal](../../factorization-domains/euclidean-domains/gcd-generates-pair.md), iterated in $\mathbb Z$ with the positive gcd.

## Proof depends on

- [An ideal inside a principal ideal is that ideal times a colon](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/colon-by-principal-ideal.md) for subideals of $(\mu)$, and cancellation of a nonzero principal factor in a domain.
- [Reductions of a finitely generated ideal and integral dependence](finite-ideal.md) for the reduction $(x^n,y^n)$ of $B$, and [Regular sequence on a module](../../local-rings/regular-sequence.md) for the two pure powers in $R$.
- The core comparison needed over an infinite field is the following equality in $R$ for the unfactored ideal $B$, without a coprimality assumption, for all sufficiently large positive integers $t$:

    $$
    \operatorname{core}(B)=\bigl((x^{n(t+1)},y^{n(t+1)}):B^{2t}\bigr).
    $$

    The [colon of two ideals](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/colon-ideal.md) has numerator $(x^{n(t+1)},y^{n(t+1)})$, not $(x^n,y^n)^{t+1}$.
- [Central exponent coverage and the normalized two-variable core colon](central-exponent-coverage-and-the-normalized-two-variable-core-colon.md) at degree $n/\delta$ with exponents $k_i/\delta$.
- [Testing a generating set suffices for the colon of a submodule](../../commutative-rings/ideals-and-ideal-operations/colon-ideals-and-ideal-quotients/testing-a-generating-set.md) reduces a colon by a finitely generated ideal to finitely many [colons by an element](../../noetherian-and-artinian-rings/primary-decomposition/colon-by-an-element.md).
- [Polynomial expansion is finite and flat of rank a power](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/finite-and-flat-and-finrank-expand-eq-po.md) for $x\mapsto x^\delta$, $y\mapsto y^\delta$, and [Tensoring with a flat module preserves exactness](../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md) for the kernel defining the colon.

## Expansion

Establish the infinite-field core comparison for $B$. Transfer the normalized colon through the exponent substitution, not the intersection of all reductions. Identify the reductions of $\mu B$ with those of $B$ under multiplication by $\mu$.

## Sources

- The rescaling is derived here. For context and notation: Claudia Polini, Bernd Ulrich and Marie A. Vitulli, [*The core of zero-dimensional monomial ideals*](https://doi.org/10.1016/j.aim.2006.07.020), *Advances in Mathematics* **211** (2007), no. 1, 72–93. Locators in [arXiv:math/0609152v2](https://arxiv.org/pdf/math/0609152v2): p. 1 for reductions and the core; Theorem 2.5, p. 5; Assumptions 6.2, p. 15; Lemma 6.3, pp. 15–16; Theorem 6.4 and its proof, p. 16 (not read; unverified).
