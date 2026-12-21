# The Euclidean remainder bound in the Gaussian integers

Let $\mathbb Z[i]=\{a+bi:a,b\in\mathbb Z\}$ with $i^2=-1$. For $x,y\in\mathbb Z[i]$ with $y\ne0$, choose the Gaussian quotient by rounding the real and imaginary coordinates of $x/y$ and let $r$ be the resulting remainder. Then $N(r)<N(y)$, where $N(a+bi)=a^2+b^2$.

Source: Mathlib, [GaussianInt, line 204](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean#L204 "GaussianInt.norm_mod_lt").
