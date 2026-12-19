# Evaluation at strictly negative integers

Let $k\ge1$ be an integer, and let $0\le x\le1$ be real. For the shift represented by $x$ in $\mathbb R/\mathbb Z$, write $\zeta(x,s)$ for the Hurwitz zeta function (the zero shift gives the Riemann zeta function). Its value at $s=-k$ is $-B_{k+1}(x)/(k+1)$, where the Bernoulli polynomials are given by $te^{xt}/(e^t-1)=\sum_{j\ge0}B_j(x)t^j/j!$.

Source: Mathlib, [HurwitzZetaValues, line 187](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/HurwitzZetaValues.lean#L187 "HurwitzZeta.hurwitzZeta_neg_nat").
