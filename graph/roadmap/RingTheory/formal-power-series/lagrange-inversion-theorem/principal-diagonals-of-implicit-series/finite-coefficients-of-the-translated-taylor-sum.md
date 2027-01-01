# Finite coefficients of the translated Taylor sum

Let $K$ be a field of arbitrary characteristic. Write
$P(X,Y) = \sum_{j\ge 0} a_j(X)Y^j$ in $K[[X,Y]]$, where each $a_j$ lies in $K[[X]]$.
Take $f \in K[[X]]$ with $f(0)=0$. For each integer $m \ge 0$, take the binomial partial
derivative $P_Y^{[m]}$ in $Y$ before substituting $f(X)$ for $Y$. Define

$$
T(X,Y) = \sum_{m\ge 0} (Y-f(X))^m P_Y^{[m]}(X,f(X)).
$$

Brackets extract the coefficient of the enclosed monomial. For every pair of
nonnegative integers $u,k$, the coefficient of $X^uY^k$ in this sum has only
finitely many contributions and is given by

$$
[X^uY^k]T(X,Y)
= \sum_{j=k}^{u+k} \left([X^u]\bigl(a_j(X)f(X)^{j-k}\bigr)\right)
  \sum_{m=k}^{j} (-1)^{m-k}\binom{j}{m}\binom{m}{k}.
$$

The binomial coefficients act in $K$ by repeated addition. A zeroth power is $1$,
including when $f=0$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Binomial partial derivative of a bivariate formal series](binomial-partial-derivative.md)
- [Admissible families of formal power series](../coefficientwise-substitution-of-power-series/admissible-families.md)
- [Adic evaluation of a power series](../../power-series-quotients-and-subrings/power-series-coordinates-on-a-tower-with-prescri/adic-eval.md), for evaluation at $X$ and $f(X)$.

## Proof depends on

- [Only finitely many source monomials contribute to a given coefficient](../coefficientwise-substitution-of-power-series/finite-contributions.md)
- [The coefficient of a multivariate formal substitution](../coefficientwise-substitution-of-power-series/coefficient-formula.md)
- [Binomial theorem in a commutative semiring](../../../../Combinatorics/binomial-coefficients/binomial-sums/binomial-theorem.md)

## Expansion

The finite formula is derived here. It remains to verify that coefficient extraction
permits the change in summation order and that the upper limit $u+k$ works for all
$f$ with zero constant term.

## Sources

- For the Taylor sum and binomial derivative convention, Yining Hu,
  [*Implicit Function Theorem for Formal Power Series*](https://math.colgate.edu/~integers/sjs9/sjs9.pdf),
  *Integers* **18A** (2018), A9, Proposition 1, formula $({*})$, p. 2,
  and its coefficient calculation on p. 3 (not read; unverified).
