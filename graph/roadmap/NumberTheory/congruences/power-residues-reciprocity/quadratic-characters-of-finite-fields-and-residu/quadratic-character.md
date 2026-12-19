# Quadratic character of a finite field

Let $F$ be a finite field with decidable equality. Its quadratic character is the multiplicative character $\chi:F\to\mathbb Z$ given by

$$
\chi(a)=
\begin{cases}
0 & a=0,\\
1 & a\ne0\text{ and }a=b^2\text{ for some }b\in F,\\
-1 & a\text{ is not a square in }F.
\end{cases}
$$

Thus $\chi(1)=1$ and $\chi(ab)=\chi(a)\chi(b)$ for all $a,b\in F$. The definition also applies in characteristic two.

## Sources

- Mathlib, [`quadraticChar`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean#L120-L124 "quadraticChar") and [`quadraticCharFun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean#L45-L47 "quadraticCharFun"), for the multiplicative character and its values.
