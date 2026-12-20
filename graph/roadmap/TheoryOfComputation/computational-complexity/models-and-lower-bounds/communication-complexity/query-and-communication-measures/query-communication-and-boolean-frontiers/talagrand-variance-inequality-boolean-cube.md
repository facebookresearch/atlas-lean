# Talagrand's variance inequality on the Boolean cube

There is an absolute constant $C>0$ such that for every integer $n\ge 0$ and every $f:\{-1,1\}^n\to\mathbb R$, under the uniform probability measure, $\operatorname{Var}(f)\le C\sum_{i=1}^n \frac{\|D_i f\|_2^2}{1+\ln(\|D_i f\|_2/\|D_i f\|_1)}$. Here $D_i f(x)=(f(x^{(i\mapsto 1)})-f(x^{(i\mapsto -1)}))/2$, both norms use that same measure, and a coordinate with $D_i f\equiv 0$ contributes zero.

## Expansion

Proof prerequisites:

- [Hypercontractivity Theorem (Bonami–Beckner)](../../../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md)

## Sources

- M. Talagrand, "On Russo's approximate zero-one law", *The Annals of Probability* 22(3):1576–1587, 1994, Theorem 1.5, [https://doi.org/10.1214/aop/1176988612](https://doi.org/10.1214/aop/1176988612).
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, [https://doi.org/10.1017/CBO9781139814782](https://doi.org/10.1017/CBO9781139814782).
