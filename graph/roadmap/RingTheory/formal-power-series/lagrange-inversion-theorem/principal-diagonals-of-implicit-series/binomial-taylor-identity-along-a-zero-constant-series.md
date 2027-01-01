# Binomial Taylor identity along a zero-constant series

Let $K$ be a field of arbitrary characteristic. Take $P \in K[[X,Y]]$ and
$f \in K[[X]]$ with $f(0)=0$. Then in $K[[X,Y]]$ we have

$$
P(X,Y) = \sum_{m\ge 0} (Y-f(X))^m P_Y^{[m]}(X,f(X)).
$$

Here $P_Y^{[m]}$ is the binomial partial derivative of order $m$ in $Y$.
Apply it before substituting $f(X)$ for $Y$. Both substitution and summation
are coefficientwise. The order-zero derivative is $P$ itself, and the formula
requires no division by factorials.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Binomial partial derivative of a bivariate formal series](binomial-partial-derivative.md)
- [Admissible families of formal power series](../coefficientwise-substitution-of-power-series/admissible-families.md)
- [Adic evaluation of a power series](../../power-series-quotients-and-subrings/power-series-coordinates-on-a-tower-with-prescri/adic-eval.md), for evaluation at $X$ and $f(X)$.

## Proof depends on

- [Binomial theorem in a commutative semiring](../../../../Combinatorics/binomial-coefficients/binomial-sums/binomial-theorem.md)
- [Finite coefficients of the translated Taylor sum](finite-coefficients-of-the-translated-taylor-sum.md)

## Related results

- [Taylor's formula for formal power series](../../taylor-formula.md) uses ordinary derivatives over a $\mathbb Q$-algebra.

## Sources

- Yining Hu, [*Implicit Function Theorem for Formal Power Series*](https://math.colgate.edu/~integers/sjs9/sjs9.pdf),
  *Integers* **18A** (2018), A9, Proposition 1, formula $({*})$, p. 2,
  and its coefficient calculation on p. 3 (not read; unverified).
