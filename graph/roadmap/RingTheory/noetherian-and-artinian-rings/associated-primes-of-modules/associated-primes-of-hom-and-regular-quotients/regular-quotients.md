# Changing a nonzerodivisor inside a fixed prime

Let $R$ be a commutative Noetherian ring with identity, $M$ a finitely generated $R$-module, and $\mathfrak p$ a prime ideal of $R$. Choose $x,y\in\mathfrak p$ such that multiplication by $x$ on $M$ is injective and multiplication by $y$ on $M$ is injective. Write $xM=\{xm:m\in M\}$ and likewise for $yM$. For an $R$-module $X$, a prime belongs to $\operatorname{Ass}_R(X)$ if it equals the annihilator of some nonzero element of $X$.

For this prime one has

$$\mathfrak p\in\operatorname{Ass}_R(M/xM)\quad\Longleftrightarrow\quad\mathfrak p\in\operatorname{Ass}_R(M/yM).$$

## Depends on

- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [The zero divisors on a module over a Noetherian ring are the elements of its associated primes](../zero-divisors-associated-primes.md), for zero divisors on a module and its associated primes over a Noetherian ring.

## Proof depends on

- [Associated primes of the module of linear maps](hom-module.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Support of the quotient M/IM of a finitely generated module](../../../modules/support-quotient-by-ideal-times-module.md), for the membership of $\mathfrak p$ in the support of $R/\mathfrak p$.

## Expansion

The missing comparisons are left exactness of $\operatorname{Hom}_R(R/\mathfrak p,-)$ and the snake-lemma identification of the kernel of $y$ on $M/xM$ with the kernel of $x$ on $M/yM$ (Altman–Kleiman (5.18), (5.13), as used in the proof of (17.27)).

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Proposition (17.27), pp. 104–105; the final step of the proof uses Proposition (17.25). Definition (17.1), p. 101, fixes the convention on associated primes.
