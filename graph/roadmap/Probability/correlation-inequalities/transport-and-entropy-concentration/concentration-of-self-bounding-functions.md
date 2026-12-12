# Concentration of self-bounding functions

Nonnegative self-bounding functions of independent variables concentrate around their mean like Poisson variables: the variance is at most the mean and both tails are sub-Poissonian (Boucheron, Lugosi and Massart).

**Theorem (Boucheron, Lugosi and Massart).** Let $X_1,\dots,X_n$ be independent (not necessarily identically distributed) random variables with values in measurable spaces $\mathcal X_1,\dots,\mathcal X_n$, and let $f:\prod_i\mathcal X_i\to[0,\infty)$ be self-bounding: there are measurable $f_i:\prod_{j\ne i}\mathcal X_j\to\mathbb{R}$ such that for all $x$,

$$
0\le f(x)-f_i(x^{(i)})\le1\quad\text{for every }i,\qquad\sum_{i=1}^n\big(f(x)-f_i(x^{(i)})\big)\le f(x),
$$

where $x^{(i)}$ omits the $i$-th coordinate. Let $Z=f(X_1,\dots,X_n)$. Then $\operatorname{Var}Z\le EZ$. If $EZ=0$ then $Z=0$ almost surely; if $EZ>0$ then for every $t>0$,

$$
P(Z\ge EZ+t)\le\exp\Big(-\frac{t^2}{2EZ+2t/3}\Big),\qquad P(Z\le EZ-t)\le\exp\Big(-\frac{t^2}{2EZ}\Big).
$$

## Expansion

The variance bound is the Efron-Stein inequality for independent, not necessarily identically distributed, coordinates in conditional-variance form, $\operatorname{Var}Z\le\sum_iE[(Z-Z_i)^2]$ with $Z_i=f_i(X^{(i)})$, combined with $\sum_i(Z-Z_i)^2\le\sum_i(Z-Z_i)\le Z$; this general Efron-Stein inequality is a page to add (the existing finite-product version, with a common finite alphabet and weight, is only a special case and is not used). The tail bounds use the entropy method: tensorization of entropy for product measures gives a modified logarithmic Sobolev inequality for $e^{\lambda Z}$, which yields a differential inequality for $\psi(\lambda)=\log Ee^{\lambda(Z-EZ)}$ whose solution is bounded by the Poisson log-Laplace transform $EZ\,(e^{\lambda}-\lambda-1)$; Chernoff's method converts this to the stated tails. Pages needed: Efron-Stein for independent coordinates, tensorization of entropy and the modified log-Sobolev inequality.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Boucheron, G. Lugosi and P. Massart, A sharp concentration inequality with applications, Random Structures and Algorithms 16(3) (2000), 277-292, main theorem, <https://doi.org/10.1002/(SICI)1098-2418(200005)16:3%3C277::AID-RSA4%3E3.0.CO;2-1>
- S. Boucheron, G. Lugosi and P. Massart, Concentration Inequalities: A Nonasymptotic Theory of Independence, Oxford University Press (2013), Chapter 6 (The Entropy Method), <https://doi.org/10.1093/acprof:oso/9780199535255.001.0001>
