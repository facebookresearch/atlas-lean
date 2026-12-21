# Testing integral closure of an ideal modulo minimal primes

For an ideal $I$ in a commutative ring $R$ with identity, write
$\pi:R\to R_{\mathrm{red}}=R/\sqrt{(0)}$ for the quotient by the nilradical. Then

$$ \pi(\overline I)=\overline{\pi(I)},\qquad
\overline I=\pi^{-1}\!\left(\overline{\pi(I)}\right). $$

There is also a test for membership: for every $x\in R$ one has $x\in\overline I$
exactly when, for each minimal prime $P$ of $R$, the class of $x$ in $R/P$ belongs
to the integral closure of $(I+P)/P$ in $R/P$. The set of minimal primes is not
assumed finite, and the ring need not be Noetherian.

## Depends on

- [Integral dependence over an ideal](integral-over-an-ideal.md)
- [The integral closure of an ideal is an integrally closed ideal](closed-ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Radical of an ideal](../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)

## Proof depends on

- [The radical of an ideal is the intersection of the prime ideals containing it](../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md)

## Sources

- I. Swanson and C. Huneke, [*Integral Closure of Ideals, Rings, and Modules*](https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf), London Mathematical Society Lecture Note Series 336, author-hosted PDF of July 5, 2024, Proposition 1.1.5(1)–(2), pp. 3–4.
