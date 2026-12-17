# Divided-power operations on an ideal

Let $I$ be an ideal in a commutative semiring $A$ with identity. A divided-power structure on $I$ consists of operations $\gamma_n:A\to A$, one for each $n\geq0$. Off $I$ all of their values are zero, including those of $\gamma_0$. On $I$, the zeroth operation has constant value $1$, the first is the identity, and every operation of positive index takes values in $I$.

For $x,y\in I$, $a\in A$ and nonnegative indices $m,n$, the addition, scaling and multiplication rules are

$$
\begin{aligned}
\gamma_n(x+y)&=\sum_{i+j=n}\gamma_i(x)\gamma_j(y),\\
\gamma_n(ax)&=a^n\gamma_n(x),\\
\gamma_m(x)\gamma_n(x)&=\binom{m+n}{m}\gamma_{m+n}(x).
\end{aligned}
$$

For $n>0$, iteration is prescribed by

$$
\gamma_m(\gamma_n(x))=\frac{(mn)!}{m!\,(n!)^m}\,\gamma_{mn}(x).
$$

The fraction denotes an integer coefficient mapped into $A$, not division in $A$.

## Related results

- [Divided-power ideal](../../../../Algebra/polynomials/multivariate-polynomials/deep-power-sum-congruences/is-divided-power-ideal.md)
- [Ideals with divided powers are divided-power ideals](../../../../Algebra/polynomials/multivariate-polynomials/deep-power-sum-congruences/is-divided-power-ideal-2.md)

## Sources

- The Stacks Project, *Divided Power Algebra*, [Definition 23.2.1 (Tag 07GL)](https://stacks.math.columbia.edu/tag/07GL), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for commutative rings and operations on ideal elements. The declaration uses commutative semirings, includes both zero indices in the product rule, and extends the operations by zero outside the ideal.
- Mathlib: [DividedPowers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DividedPowers/Basic.lean#L76 "DividedPowers").
