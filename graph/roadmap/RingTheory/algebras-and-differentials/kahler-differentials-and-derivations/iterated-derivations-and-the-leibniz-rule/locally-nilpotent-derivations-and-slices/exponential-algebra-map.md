# The exponential map of a locally nilpotent derivation

**Lemma (Derksen, §3, pp. 4–5).** Let $B$ be a nonzero commutative algebra over a field $k$ of characteristic zero, let $D$ be a locally nilpotent $k$-derivation of $B$, and let $T$ be an indeterminate. The map

$$\Psi_D:B\longrightarrow B[T],\qquad b\longmapsto\sum_{i\geq 0}\frac{D^i(b)}{i!}T^i$$

is a $k$-algebra homomorphism. Here $D^0$ is the identity, and each sum has only finitely many nonzero terms.

## Depends on

- [The additive order of one determines the characteristic](../../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Local nilpotence of a derivation](local-nilpotence.md)

## Proof depends on

- [Factorial-normalized iterated Leibniz rule](../iterated-leibniz-rule/iterate-mul-div.md)

## Proof

Characteristic zero makes each factorial invertible in $k$, and local nilpotence makes the sum a polynomial for each input. The map is additive because each iterate of $D$ is $k$-linear. It fixes the scalars because $D(1)=0$ and $D$ is $k$-linear.

For $b,c\in B$ and a nonnegative integer $n$, the coefficient of $T^n$ in $\Psi_D(bc)$ is, by the factorial-normalized iterated Leibniz rule,

$$\frac{D^n(bc)}{n!}=\sum_{i=0}^n\frac{D^i(b)}{i!}\frac{D^{n-i}(c)}{(n-i)!}.$$

This is also the coefficient of $T^n$ in $\Psi_D(b)\Psi_D(c)$. Thus $\Psi_D$ preserves multiplication.

## Sources

- Harm Derksen, [*Locally Nilpotent Derivations*](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/09/LND1.pdf), author’s PDF of 24 July 2014, §3, pp. 4–5, definition and proof of the exponential algebra map; §1, Definition 1.1, p. 1, and the calculation of $D(1)$ in the discussion of units, p. 2.
