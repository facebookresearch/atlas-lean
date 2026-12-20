# Elements outside a prime of a valuation domain divide that prime

Let $V$ be a valuation domain and $\mathfrak p$ a prime ideal of $V$. For every $s\in V\setminus\mathfrak p$ and every $x\in\mathfrak p$, the fraction $x/s$ in the fraction field of $V$ belongs to $\mathfrak p$, viewed inside that field. Equivalently, $s\mathfrak p=\mathfrak p$, where $s\mathfrak p=\{su:u\in\mathfrak p\}$.

## Proof

Since $0\in\mathfrak p$, the denominator $s$ is nonzero. If $x=0$, the quotient is zero. Otherwise, if $x/s$ were outside $V$, the valuation-subring criterion would give $s/x\in V$. This would imply $s=x(s/x)\in\mathfrak p$, contrary to the choice of $s$. Thus $x/s\in V$, and primeness applied to $s(x/s)=x\in\mathfrak p$ gives $x/s\in\mathfrak p$ because $s\notin\mathfrak p$.

## Depends on

- [Valuation subrings of a field](../../valuation-rings/discrete-valuation-rings/valuation-subring.md)
- [Prime ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Fraction classes of an integral domain form a field](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [The canonical map into the field of fractions is injective](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)

## Proof depends on

- [Valuation subrings of a field](../../valuation-rings/discrete-valuation-rings/valuation-subring.md)
- [Prime ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)

## Sources

- R. Gilmer, [*On complete integral closure and Archimedean valuation domains*](https://doi.org/10.1017/S1446788700000458), J. Austral. Math. Soc. Ser. A 61 (1996), 377–380, p. 378, first paragraph, gives the localization formula for the complete integral closure of a valuation domain. The proof above supplies the ideal calculation used to show that such a localization consists of almost integral elements.
