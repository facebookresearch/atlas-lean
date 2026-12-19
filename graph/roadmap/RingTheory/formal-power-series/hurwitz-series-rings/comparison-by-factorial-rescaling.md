# Factorial rescaling identifies rational Hurwitz series with ordinary power series

Let $R$ be a commutative $\mathbb Q$-algebra. The map from the Hurwitz algebra $H(R)$ to the ordinary formal series ring $R[[t]]$ given by

$$
(a_n)_{n\geq0}\longmapsto \sum_{n\geq0}\frac{a_n}{n!}t^n
$$

is a ring isomorphism. It identifies the left shift on $H(R)$ with formal differentiation in $t$. The multiplication on the target is the usual Cauchy product.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The Hurwitz series algebra on sequences](the-sequence-algebra.md)
- [The left shift is a derivation for Hurwitz multiplication](the-shift-derivation.md)
- [Binomial (Hurwitz) product of power series](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/binomial-product.md)

## Proof depends on

- [Coefficients of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/coeff-binomial-product.md)
- [The left shift is a derivation for Hurwitz multiplication](the-shift-derivation.md)

## Expansion

- Define the *Cauchy product* on $R[[t]]$ by $\bigl(\sum_n c_nt^n\bigr)\bigl(\sum_n e_nt^n\bigr)=\sum_n\bigl(\sum_{j=0}^n c_je_{n-j}\bigr)t^n$ (used without proof in Ng, 2026, Example 2.1, arXiv v3, p. 4).
- Define *formal differentiation* on $R[[t]]$ by $\frac{d}{dt}\sum_n c_nt^n=\sum_n(n+1)c_{n+1}t^n$ (used without proof in Ng, 2026, Example 2.1, arXiv v3, p. 4).
- Prove that the maps $(a_n)\mapsto\sum_n\frac{a_n}{n!}t^n$ and $\sum_n c_nt^n\mapsto(n!\,c_n)$ between $H(R)$ and $R[[t]]$ are mutually inverse (not covered in Keigher and Srinivasan, 2011, §1).
- Prove that for all $n\ge0$ and $a_k,b_k\in R$ one has $n!\sum_{k=0}^n\frac{a_k}{k!}\cdot\frac{b_{n-k}}{(n-k)!}=\sum_{k=0}^n\binom nk a_kb_{n-k}$ (not covered in Keigher and Srinivasan, 2011, §1).

## Sources

- W. F. Keigher and V. R. Srinivasan, [*Linear Differential Equations and Hurwitz Series*](https://arxiv.org/pdf/1103.0170v1), *Banach Center Publications* **94** (2011), 205–213, DOI `10.4064/bc94-0-13`, §1, the factorial-rescaling isomorphism on p. 206, for a ring containing the rationals.
- G. Ng, [*Taylor Morphisms*](https://arxiv.org/pdf/2308.11731v3), *Journal of Algebra* **701** (2026), 219–255, DOI `10.1016/j.jalgebra.2026.04.028`. Locators in arXiv:2308.11731v3: Example 4.4 and the remark following it, pp. 7–8, for the differential-ring isomorphism over a rational algebra, here in one variable.
