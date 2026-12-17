# The size of a coefficient with a strictly dominant convolution term

Let $f$ and $g$ be formal power series over a unital ring $R$ in variables from a set with decidable equality. Write $a_u$ and $b_v$ for their coefficients at finite-support exponents $u$ and $v$. Suppose $w:R\to\mathbb R$ satisfies, for all $x,y\in R$,

$$
 w(x+y)\le\max\{w(x),w(y)\},\qquad w(xy)=w(x)w(y),\qquad w(-x)=w(x).
$$

Choose exponents $i,j$. Suppose every pair $(u,v)\ne(i,j)$ with $u+v=i+j$ satisfies $w(a_u b_v)<w(a_i)w(b_j)$. Then the coefficient of $fg$ at $i+j$ has value

$$
 w\bigl((fg)_{i+j}\bigr)=w(a_i b_j).
$$

The strict comparison is only with other terms of that same coefficient. It involves no radii and assumes no boundedness of either series.

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727 (fall 2004, PDF dated 23 September 2004), proof of Lemma 1(c), p. 2, for the unique dominant summand in the convolution of two strictly convergent series over a complete ultrametric field. The pinned coefficient statement allows any specified pair satisfying the displayed inequalities.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.antidiagonal_dominant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/GaussNorm.lean#L210 "MvPowerSeries.antidiagonal_dominant").
