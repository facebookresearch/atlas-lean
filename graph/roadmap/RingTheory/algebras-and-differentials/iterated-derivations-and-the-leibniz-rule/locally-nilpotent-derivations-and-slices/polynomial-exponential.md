# The polynomial exponential of a locally nilpotent derivation

**Lemma (Derksen, §3, p. 4).** Let $k$ be a field of characteristic zero, let $B$ be a nonzero commutative $k$-algebra, and let $D$ be a locally nilpotent $k$-derivation of $B$. For an indeterminate $T$, the formula

$$\Psi_D(b)=\sum_{i\geq 0}\frac{D^i(b)}{i!}T^i \qquad (b\in B)$$

with $D^0$ the identity defines a $k$-algebra homomorphism $\Psi_D:B\to B[T]$. The sum is finite for each $b$ by local nilpotence. The factorial-normalized iterated Leibniz rule identifies the coefficient of $T^n$ in $\Psi_D(bc)$ with the sum of the coefficient products of indices $i,j\geq 0$ with $i+j=n$ in $\Psi_D(b)\Psi_D(c)$.

## Depends on

- [The additive order of one determines the characteristic](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Local nilpotence of a derivation](local-nilpotence.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Factorial-normalized iterated Leibniz rule](../iterated-leibniz-rule/iterate-mul-div.md)

## Sources

- Harm Derksen, [*Locally Nilpotent Derivations*](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/09/LND1.pdf), author’s PDF of 24 July 2014, §3, p. 4, definition of the exponential map and calculation of its value on a product.
