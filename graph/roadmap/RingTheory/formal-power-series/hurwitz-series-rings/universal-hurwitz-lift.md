# The universal Hurwitz lift of a ring homomorphism

Let $R,S$ be commutative rings with identity and let $d:R\to R$ be a derivation. For every unital ring homomorphism $f:R\to S$ there is exactly one unital ring homomorphism $F:R\to H(S)$ such that $(F(r))_0=f(r)$ for all $r$ and $D\circ F=F\circ d$, where $D$ shifts Hurwitz coefficients to the left. Its coefficient of index $n$ is

$$
(F(r))_n=f(d^n(r)),\qquad n\geq0,
$$

with $d^0$ the identity. Taking the zeroth coefficient gives the natural bijection from differential homomorphisms $(R,d)\to(H(S),D)$ to ring homomorphisms $R\to S$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The Hurwitz series algebra on sequences](the-sequence-algebra.md)
- [The left shift is a derivation for Hurwitz multiplication](the-shift-derivation.md)
- [Constant coefficient of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/constant-coeff-binomial-product.md)

## Proof depends on

- [Leibniz rule for iterated derivations](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/iterated-leibniz-rule/iterate-mul.md)
- [Coefficients of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/coeff-binomial-product.md)
- [The left shift is a derivation for Hurwitz multiplication](the-shift-derivation.md)
- [Constant coefficient of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/constant-coeff-binomial-product.md)

## Expansion

- Define a *differential ring homomorphism* $(R,d)\to(S,\partial)$ as a ring homomorphism $\varphi:R\to S$ with $\varphi(d(a))=\partial(\varphi(a))$ for all $a\in R$ (Ng, 2026, §2, arXiv v3, p. 3).
- Prove that the coefficient of index $n$ of a Hurwitz series $x$ is the zeroth coefficient of $D^n(x)$ (not covered in Keigher and Srinivasan, 2011, §1).
- Prove that a differential ring homomorphism $F:(R,d)\to(H(S),D)$ satisfies $(F(r))_n=(F(d^n(r)))_0$ for all $r$ and $n$ (used without proof in Keigher and Srinivasan, 2011, Proposition 1.1, arXiv p. 2, citing W. F. Keigher, *On the ring of Hurwitz series*, Comm. Algebra 25 (1997), 1845–1859).

## Sources

- W. F. Keigher and V. R. Srinivasan, [*Linear Differential Equations and Hurwitz Series*](https://arxiv.org/pdf/1103.0170v1), *Banach Center Publications* **94** (2011), 205–213, DOI `10.4064/bc94-0-13`, §1, Proposition 1.1, p. 206, for the natural bijection and the formula for its inverse.
- G. Ng, [*Taylor Morphisms*](https://arxiv.org/pdf/2308.11731v3), *Journal of Algebra* **701** (2026), 219–255, DOI `10.1016/j.jalgebra.2026.04.028`. Locators in arXiv:2308.11731v3: Example 4.4, pp. 7–8, for the Hurwitz morphism formula, specialized to one derivation.
