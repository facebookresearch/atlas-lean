# Euclidean comparison for the ring of unit fractions

Let $D$ be a commutative integral domain. Suppose $f:D\setminus\{0\}\to\mathbb Z$ satisfies $f(ab)\ge f(a)$ for nonzero $a,b$, and division of $b$ by $a$ gives $b=aq+r$ with $r=0$ or $f(r)<f(a)$. In $K=\operatorname{Frac}(D)$ let $R(D)$ be the smallest unital subring containing $1/d$ for all nonzero $d\in D$.

If $a,b\ne0$ and $f(a)\le f(b)$, then $a/b\in R(D)$. Consequently $R(D)$ is a valuation subring of $K$, possibly equal to $K$.

## Depends on

- [A natural-number Euclidean function on an integral domain](../euclidean-division.md): subtract the value at one for the integer-valued convention.
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Valuation subrings of a field](../../../valuation-rings/discrete-valuation-rings/valuation-subring.md)

## Proof depends on

- Strong induction on the nonnegative integer $f(a)-f(1)$.

## Expansion

Check the source for the direction of comparison. Prove the quotient in the division of $b$ by $a$ is nonzero before taking its reciprocal, and handle a zero remainder separately.

## Sources

- Neil Epstein, *The unit fractions from a Euclidean domain generate a DVR*, DOI 10.1007/s11587-024-00922-0, for the reciprocal-ring setting.
