# Maps out of the splitting algebra classify complete ordered factorizations

Let $A$ be a commutative ring with identity and $f\in A[T]$ a monic polynomial of degree $n\geq1$. Write $S$ for its splitting algebra and $\tau_1,\ldots,\tau_n$ for the ordered universal roots. For each commutative $A$-algebra $B$ with structure map $\phi:A\to B$, the assignment $u\mapsto(u(\tau_1),\ldots,u(\tau_n))$ gives a bijection

$$\operatorname{Hom}_{A\text{-alg}}(S,B)\ \simeq\ \big\{(b_1,\ldots,b_n)\in B^n:\ \phi(f)(T)=\prod_{i=1}^n(T-b_i)\text{ in }B[T]\big\}.$$

Here $\phi(f)$ is obtained coefficientwise. A given ordered factorization determines exactly one map. There is no requirement that its entries be distinct or that its linear factors be coprime.

## Depends on

- [The coefficient presentation of the splitting algebra](presentation.md)
- [The universal roots give a complete factorization](universal-factorization.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [The universal roots give a complete factorization](universal-factorization.md)
- [The coefficient presentation of the splitting algebra](presentation.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Coefficients of a product of affine linear polynomials](../../../Algebra/polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md)

## Expansion

An ordered tuple defines polynomial evaluation on the independent variables; equality of the product coefficients is what kills the defining ideal and gives the unique map on the quotient.

## Related results

- [Maps from the universal ring classify ordered factorizations](https://github.com/facebookresearch/atlas-lean/blob/f5861ab4cc2345418a431bf9987f1606c836ef60/graph/roadmap/RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/universal-factorization-rings/maps-and-factorizations.md)
- [Splitting fields are unique up to base-field isomorphism](https://github.com/facebookresearch/atlas-lean/blob/d56afed6ea4616d3caed3a19d61a23af82b51d0c/graph/roadmap/FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/uniqueness-of-splitting-fields.md)

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), J. Algebra Appl. 4 (2005), 59–75; arXiv:math/0211125v1, §1.3 and its proof, pp. 3–4, together with the complete factorization (1.2.1).
