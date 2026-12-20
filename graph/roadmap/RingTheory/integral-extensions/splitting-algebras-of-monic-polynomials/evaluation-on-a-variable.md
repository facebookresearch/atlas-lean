# Evaluation sends each variable to its assigned value

Let $R$ and $B$ be commutative semirings with identity, with $B$ an $R$-algebra. For a set $I$ and a family $b:I\to B$, write $\operatorname{ev}_b:R[X_i\mid i\in I]\to B$ for polynomial evaluation using the structure map on coefficients. For every $i\in I$,

$$
\operatorname{ev}_b(X_i)=b(i).
$$

## Sources

- Mathlib, [`MvPolynomial.aeval_X`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L569-L590).
