# Binomial partial derivative of a bivariate formal series

Let $K$ be a field of arbitrary characteristic. Write $P\in K[[X,Y]]$ as $P(X,Y)=\sum_{j\ge0}a_j(X)Y^j$ with $a_j\in K[[X]]$. For a nonnegative integer $m$, the **binomial partial derivative** of order $m$ in $Y$ is

$$
P_Y^{[m]}(X,Y)=\sum_{j\ge m}\binom{j}{m}a_j(X)Y^{j-m}.
$$

The binomial coefficient counts the $m$-element subsets of a $j$-element set and acts by repeated addition. This definition includes $m=0$ and involves no division by a factorial.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Admissible families of formal power series](../coefficientwise-substitution-of-power-series/admissible-families.md), for formal series indexed by exponent vectors.

## Proof depends on

None; this is a definition.

## Related results

- [Hasse differentiation of order $k$](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/definition.md), for the corresponding operation on polynomials.

## Sources

- Yining Hu, [*Implicit Function Theorem for Formal Power Series*](https://math.colgate.edu/~integers/sjs9/sjs9.pdf), *Integers* **18A** (2018), A9, Definition 1, p. 2.
