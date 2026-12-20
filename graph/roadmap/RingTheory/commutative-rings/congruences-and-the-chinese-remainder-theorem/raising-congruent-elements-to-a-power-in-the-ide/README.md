# Raising congruent elements to a power in the ideal gains one ideal power

Let $I$ be an ideal in a commutative ring $R$, let $p$ be a natural number whose image in $R$ lies in $I$, and let $m$ be a positive integer. If $x,y\in R$ satisfy $x-y\in I^m$, then $x^p-y^p\in I^{m+1}$. The exponent $p$ need not be prime.

## Idea

Factor the difference of powers. Modulo the ideal, the terms of the geometric sum agree, so their sum is a multiple of the exponent and vanishes there. This supplies the extra ideal factor.

## Statements

- [Gaining one power of the ideal (`SModEq.pow_add_one`)](gaining-one-power-of-the-ideal.md)
