# A nonzero prime supplies common denominators in its localization

Let $V$ be a valuation domain with fraction field $K$, and let $\mathfrak p$ be a nonzero prime ideal of $V$. Write $V_{\mathfrak p}=\{a/s\in K:a\in V,\ s\in V\setminus\mathfrak p\}$ for the localization of $V$ at $\mathfrak p$. For every $z\in V_{\mathfrak p}$, every $0\ne x\in\mathfrak p$, and every positive integer $n$, one has $xz^n\in\mathfrak p$. In particular, $V_{\mathfrak p}$ is contained in the complete integral closure of $V$ in $K$.

## Proof

Write $z=a/s$ with $a\in V$ and $s\in V\setminus\mathfrak p$. Since $\mathfrak p$ is prime, $s^n\notin\mathfrak p$ for every positive integer $n$. Division by $s^n$ therefore gives $x/s^n\in\mathfrak p$. Multiplying by $a^n\in V$ gives $xz^n=(x/s^n)a^n\in\mathfrak p$. Any nonzero $x\in\mathfrak p$ now witnesses almost integrality by the common-denominator criterion.

## Depends on

- [Valuation subrings of a field](../../valuation-rings/discrete-valuation-rings/valuation-subring.md)
- [Prime ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Fraction classes of an integral domain form a field](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [The canonical map into the field of fractions is injective](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)
- [Complete integral closure in a commutative algebra](complete-integral-closure.md)

## Proof depends on

- [Prime ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Elements outside a prime of a valuation domain divide that prime](valuation-prime-divisible-outside.md)
- [Almost integral elements and a common denominator for their powers](almost-integral-element.md)
- [Complete integral closure in a commutative algebra](complete-integral-closure.md)

## Sources

- R. Gilmer, [*On complete integral closure and Archimedean valuation domains*](https://doi.org/10.1017/S1446788700000458), J. Austral. Math. Soc. Ser. A 61 (1996), 377–380, p. 378, first paragraph, gives the fraction-field common-denominator criterion and the valuation-domain localization formula. The proof above gives a denominator explicitly for localization at any nonzero prime.
