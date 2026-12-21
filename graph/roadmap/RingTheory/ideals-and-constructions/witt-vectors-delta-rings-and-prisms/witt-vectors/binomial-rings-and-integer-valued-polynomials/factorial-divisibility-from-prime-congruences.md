# Prime congruences imply factorial divisibility

Let $R$ be a commutative ring with identity whose additive group is torsion-free. Suppose that for every prime number $p$ and every $x\in R$,

$$
x^p-x\in pR.
$$

Then for each $a\in R$ and each nonnegative integer $n$ there is a $b\in R$ such that

$$
n!\,b=\prod_{i=0}^{n-1}(a-i\cdot 1_R).
$$

Here $pR$ is the ideal of multiples of $p\cdot1_R$, and $n!\,b$ denotes repeated addition. For $n=0$ the product is $1_R$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Torsion-free abelian group](../../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [Prime number](../../../../../NumberTheory/primes-primality/prime-number.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [The recursive factorial function](../../../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md)

## Proof depends on

- [The tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md)
- [Integer-valued rational polynomials in a set of variables](integer-valued-polynomials-on-integer-tuples.md)
- [Binomial polynomials form an integral basis in one variable](binomial-polynomial-basis.md)
- [The Fermat polynomial takes integer values](fermat-polynomial.md)
- [Substitution of one univariate polynomial into another](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)
- [Natural degree is multiplicative under polynomial composition](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/degree.md)
- [Digits from repeated division](../../../../../NumberTheory/digits-numeration/digit-properties/base-expansions-of-natural-numbers/digits-from-repeated-division.md)
- [The prime exponent in a factorial from the digit sum](factorial-digit-sum.md)

## Sources

- Geoffroy Horel, [*Binomial rings and homotopy theory*](https://geoffroy.horel.org/binomial.pdf), *J. Reine Angew. Math.* **813** (2024), 283–305, §1, Definition 1.1 and Remark 1.3, p. 3 of the author’s copy: the direction from the identity being a Frobenius lift at every prime to the falling-factorial condition, attributed there to Elliott.
