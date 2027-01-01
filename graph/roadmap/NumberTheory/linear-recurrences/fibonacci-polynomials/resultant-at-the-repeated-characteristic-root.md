# Fibonacci resultant at the repeated characteristic root

In $\mathbb Q[x]$ put $F_0=0$, $F_1=1$, $L_0=2$, $L_1=x$, and extend each family
by $P_{j+2}=xP_{j+1}+P_j$ for $j\ge0$.

For every integer $n\ge1$ the signed resultant at the actual degrees satisfies

$$
\operatorname{Res}_x(F_n,x^2+4)=n^2.
$$

In fact, for either $u\in\mathbb C$ with $u^2=-1$ one has $F_n(2u)=nu^{n-1}$.
At $x=2u$ the characteristic polynomial $T^2-xT-1$ equals $(T-u)^2$.

## Depends on

- [Generalized Fibonacci polynomials](generalized-fibonacci-polynomials/generalized-fibonacci-polynomial.md)
- [Resultant as a Sylvester determinant](../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)

## Proof depends on

- [Interchanging the polynomials in a resultant](../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/interchanging-the-polynomials-in-a-resultant.md)
- [The resultant as a product of evaluations](../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md)

## Expansion

Use the recurrence at the repeated characteristic root rather than dividing by a
root difference. Check the constant case $F_1=1$ and compare with Lemma 20.

## Sources

For comparison: Rigoberto Flórez, Robinson A. Higuita and Alexander Ramírez,
*The Resultant, the Discriminant, and the Derivative of Generalized Fibonacci Polynomials*,
Journal of Integer Sequences 22 (2019), Article 19.4.4, Lemma 20.
