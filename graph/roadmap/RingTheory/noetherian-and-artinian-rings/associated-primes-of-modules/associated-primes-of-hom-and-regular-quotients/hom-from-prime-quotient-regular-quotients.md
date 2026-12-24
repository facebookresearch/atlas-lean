# Hom from a prime quotient is unchanged when switching nonzerodivisors

**Lemma (Altman–Kleiman, proof of Proposition (17.27), equation (17.27.1), pp. 104–105).** Let $R$ be a commutative Noetherian ring with identity, $M$ a finitely generated $R$-module, and $\mathfrak p$ a prime ideal of $R$. Let $x,y\in\mathfrak p$ each act injectively on $M$, and write $tM=\{tm:m\in M\}$ for $t\in R$. Writing $\operatorname{Hom}_R(A,B)$ for the $R$-module of $R$-linear maps from $A$ to $B$, one has an $R$-module isomorphism

$$\operatorname{Hom}_R(R/\mathfrak p,M/xM)\cong\operatorname{Hom}_R(R/\mathfrak p,M/yM).$$

## Depends on

- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)

## Proof depends on

- [Swapping two nonzerodivisors identifies the multiplication kernels](multiplication-kernels-regular-quotients.md)

## Proof

Let $K$ be the kernel of multiplication by $y$ on $M/xM$. By left exactness of $\operatorname{Hom}_R(R/\mathfrak p,-)$, the inclusion of $K$ induces an injection into $\operatorname{Hom}_R(R/\mathfrak p,M/xM)$ whose image is the kernel of postcomposition with multiplication by $y$. That postcomposition is zero: for any $R$-linear map $f$ out of $R/\mathfrak p$ and any $a\in R/\mathfrak p$, one has $yf(a)=f(ya)=0$ because $y\in\mathfrak p$. The induced injection is therefore an isomorphism.

The kernel comparison identifies $K$ with the kernel of multiplication by $x$ on $M/yM$. Applying the same left-exactness argument there, with $x\in\mathfrak p$, identifies $\operatorname{Hom}_R(R/\mathfrak p,K)$ with $\operatorname{Hom}_R(R/\mathfrak p,M/yM)$ as well.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, proof of Proposition (17.27), pp. 104–105, the application of left exactness (5.18) and the comparison in (17.27.1).
