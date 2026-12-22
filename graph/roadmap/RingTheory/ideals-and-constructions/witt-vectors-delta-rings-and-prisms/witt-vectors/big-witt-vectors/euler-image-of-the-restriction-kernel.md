# Euler products in the image of the restriction kernel

Let $A$ be a commutative ring with identity and $S$ a set of positive integers closed under taking positive divisors, possibly empty or infinite. Write $W(A)$ for the big Witt ring on all positive integers and $W_S(A)$ for the one indexed by $S$. Let $r_S:W(A)\to W_S(A)$ retain just the Witt coordinates in $S$.

Put $\Gamma(A)=1+tA[[t]]$ with ordinary multiplication and write $\gamma(a)=\prod_{n\ge1}(1-a_nt^n)^{-1}$ for the Euler-product isomorphism from the additive group of $W(A)$. Then

$$
\gamma(\ker r_S)=
\left\{\prod_{n\in\mathbb Z_{>0}\setminus S}(1-b_nt^n)^{-1}:
(b_n)_{n\notin S}\in A^{\mathbb Z_{>0}\setminus S}\right\}.
$$

Products are interpreted coefficientwise: through degree $d$ use just the factors with $n\le d$. An empty product is $1$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The big Witt ring determined by its ghost polynomials](../binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)
- [Restriction of big Witt vectors to fewer indices](restriction.md)
- [The Euler product identifies Witt addition with series multiplication](euler-product-isomorphism.md)
- [Kernel of a homomorphism from a group](../../../../../GroupTheory/group-basics/group-homomorphism-kernel.md), applied to the additive groups.
- [Units of the power series ring](../../../../formal-power-series/units-order-and-completion/unit-criterion.md)

## Proof depends on

The restriction and Euler-product formulas listed above also supply the coordinate test for the kernel and the factors of the image.

## Sources

- Lars Hesselholt, [*The big de Rham–Witt complex*](https://www.math.nagoya-u.ac.jp/~larsh/papers/028/lambda.pdf), [author’s manuscript of 3 December 2014](https://www.math.nagoya-u.ac.jp/~larsh/papers/028/), linked from [entry 28 of the author’s publication list](https://www.math.nagoya-u.ac.jp/~larsh/papers/) for the *Acta Mathematica* article (listing read 19 December 2026). See §1, pp. 5–7, for the truncation sets and coordinate restriction, Proposition 1.14, pp. 14–15, for the Euler product, and the proof of Addendum 1.16, p. 15, for the kernel and its image.
- Lars Hesselholt, [*The big de Rham–Witt complex*](https://arxiv.org/pdf/1006.3125v3), arXiv:1006.3125v3 (7 December 2014), §1, pp. 5–7, for truncation sets, Proposition 1.2 and restriction; Proposition 1.14, pp. 14–15, for the Euler product; proof of Addendum 1.16, p. 15, for the kernel and its image. The series group denoted by $\Gamma(A)$ here is $\Lambda(A)$ there.
- The [arXiv record](https://arxiv.org/abs/1006.3125) gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*Acta Mathematica* **214** (2015), no. 1, 135–207](https://doi.org/10.1007/s11511-015-0124-y) (not read; unverified).
