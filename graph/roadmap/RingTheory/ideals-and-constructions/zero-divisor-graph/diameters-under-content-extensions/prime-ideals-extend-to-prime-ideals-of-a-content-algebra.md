# Prime ideals extend to prime ideals of a content algebra

Let $R$ be a commutative ring with identity and $B$ a content $R$-algebra. For every prime ideal $\mathfrak p$ of $R$, the extension $\mathfrak pB$ is a prime ideal of $B$, and its preimage in $R$ is $\mathfrak p$.

## Depends on

- [Content of an element and the content-algebra conditions](content-algebra.md): content algebras and their content function.
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md): prime ideals.

## Proof depends on

- [Ideals extend and contract along a content algebra](ideals-extend-and-contract-along-a-content-algebra.md): $b\in IB$ exactly when $c(b)\subseteq I$, $\varphi^{-1}(IB)=I$, and $IB\ne B$ for a proper ideal $I$.
- A prime ideal containing a product of two ideals contains one of them (Mathlib, `Ideal.IsPrime.mul_le`).
- A prime ideal containing a power of an ideal contains the ideal (Mathlib, `Ideal.IsPrime.le_of_pow_le`).
- [A product of left ideals lies in the right factor](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/ideal-product-in-right-factor.md): a product of ideals lies in its second factor, $JK\subseteq K$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
