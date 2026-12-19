# Reciprocal signs of a Gauss hypergeometric series

Let $a,b,c$ be positive real numbers. Write the Gauss hypergeometric series at zero and its reciprocal as

$$F(x)={}_2F_1(a,b;c;x)=\sum_{n\ge0} A_n x^n,\qquad \frac{1}{F(x)}=\sum_{n\ge0} d_n x^n.$$

Here $A_n=(a)_n(b)_n/((c)_n n!)$, where $(t)_0=1$ and $(t)_n=t(t+1)\cdots(t+n-1)$ for $n\ge1$. In particular $A_0=d_0=1$. Kaluza’s sign property for $F$ says that $d_n\le0$ for every $n\ge1$.

**Sufficient conditions (Theorem 3.1).** Suppose that

$$2ab(c+1)\le(a+1)(b+1)c\qquad\text{and}\qquad c\ge a+b-1.$$

Then all the $A_n$ are strictly positive and the sequence is log-convex: $A_n^2\le A_{n-1}A_{n+1}$ for every $n\ge1$. The reciprocal coefficients satisfy $d_n\le0$ for every $n\ge1$.

**Obstruction (Theorem 3.3).** If $2ab(c+1)>(a+1)(b+1)c$, then $d_2>0$, so $F$ does not have Kaluza’s sign property. This implication does not require $c\ge a+b-1$. When $2ab(c+1)\le(a+1)(b+1)c$ but $c<a+b-1$, neither test decides the sign property.

## Depends on

- [Generalized hypergeometric coefficient](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-coefficient.md), with upper parameters $a,b$ and lower parameter $c$.
- [Generalized hypergeometric function](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-value.md), for the series near zero.
- [Positive log-convex coefficients](has-positive-log-convex-coefficients.md)

## Proof depends on

- [Generalized hypergeometric coefficient](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-coefficient.md), for the ratios of successive $A_n$ and the values of $A_1,A_2$.
- [Kaluza's bounds for the coefficients of a reciprocal power series](kaluza-coeff-inv-bounds.md), for nonpositivity once the original coefficients are positive and log-convex.
- [Adjacent ratios of Gauss hypergeometric coefficients](gauss-hypergeometric-adjacent-ratios.md), for log-convexity under the two hypotheses of Theorem 3.1.
- [Quadratic coefficient of the reciprocal Gauss hypergeometric series](gauss-hypergeometric-reciprocal-quadratic-coefficient.md), for the degree-two obstruction in Theorem 3.3.

## Sources

- Árpád Baricz, Jetro Vesti and Matti Vuorinen, [*On Kaluza’s sign criterion for reciprocal power series*](https://doi.org/10.2478/v10062-011-0009-2), *Annales UMCS, Sectio A (Mathematica)* **65** (2011), no. 2, 1–16. Theorems 3.1 and 3.3 are stated on printed p. 10; the quadratic-coefficient obstruction is proved on p. 11.
