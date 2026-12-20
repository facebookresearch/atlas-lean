# The first derivative in the Bernoulli polynomial family

Write $B_n(X)=\sum_{i=0}^n\binom ni B_i X^{n-i}$ over $\mathbb Q$, where the Bernoulli numbers use $B_1=-1/2$. For every natural $k$,

$$\frac{d}{dX}B_{k+1}(X)=(k+1)B_k(X).$$

Source: Mathlib, [BernoulliPolynomials, line 103](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/BernoulliPolynomials.lean#L103 "Polynomial.derivative_bernoulli_add_one").
