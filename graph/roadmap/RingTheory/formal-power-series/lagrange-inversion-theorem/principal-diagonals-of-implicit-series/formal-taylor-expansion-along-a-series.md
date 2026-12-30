# Formal Taylor expansion along a series in arbitrary characteristic

Let $K$ be a field of arbitrary characteristic. Take $P\in K[[X,Y]]$ and $f\in K[[X]]$ with $f(0)=0$. Write $P_Y^{[m]}$ for the binomial partial derivative of order $m$ in $Y$. Then in $K[[X,Y]]$,

$$
P(X,Y)=\sum_{m\ge0}(Y-f(X))^m P_Y^{[m]}(X,f(X)).
$$

The evaluation on the right substitutes $f(X)$ for $Y$ after taking the derivative. Both the substitution and the sum are interpreted coefficientwise.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Binomial partial derivative of a bivariate formal series](binomial-partial-derivative.md)
- [Admissible families of formal power series](../coefficientwise-substitution-of-power-series/admissible-families.md)
- [Adic evaluation of a power series](../../power-series-quotients-and-subrings/power-series-coordinates-on-a-tower-with-prescri/adic-eval.md), for evaluation at the series $X$ and $f(X)$.

## Proof depends on

- [Only finitely many source monomials contribute to a given coefficient](../coefficientwise-substitution-of-power-series/finite-contributions.md)
- [The coefficient of a multivariate formal substitution](../coefficientwise-substitution-of-power-series/coefficient-formula.md)
- The alternating sum of products of two binomial coefficients in the proof of Proposition 1, p. 3.

## Expansion

- A finite coefficient formula for $[X^uY^k]$ in the Taylor sum, for nonnegative integers $u,k$.
- The alternating binomial identity over a field of arbitrary characteristic.

## Related results

- [Taylor's formula for formal power series](../../taylor-formula.md), for a different expansion using ordinary derivatives over a $\mathbb Q$-algebra.

## Sources

- Yining Hu, [*Implicit Function Theorem for Formal Power Series*](https://math.colgate.edu/~integers/sjs9/sjs9.pdf), *Integers* **18A** (2018), A9, Proposition 1, formula $({*})$, p. 2, and its coefficient calculation on p. 3.
