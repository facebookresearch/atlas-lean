# Karamata's Tauberian theorem

For a nondecreasing function on the half-line, regular variation at infinity is equivalent to regular variation of its Laplace-Stieltjes transform at zero, with an explicit Gamma-function constant.

**Theorem (Karamata's Tauberian theorem).** Let $U:\mathbb{R}\to[0,\infty)$ be nondecreasing and right-continuous with $U(x)=0$ for $x<0$, and suppose its Laplace-Stieltjes transform

$$
\hat U(s)=\int_{[0,\infty)}e^{-sx}\,dU(x)
$$

is finite for every $s>0$. Let $\ell$ be slowly varying at infinity, $c\ge0$ and $\rho\ge0$. Then

$$
U(x)\sim\frac{c\,x^\rho\,\ell(x)}{\Gamma(1+\rho)}\quad(x\to\infty)\qquad\Longleftrightarrow\qquad\hat U(s)\sim c\,s^{-\rho}\,\ell(1/s)\quad(s\downarrow0),
$$

where for $c=0$ both sides are read as $U(x)=o(x^\rho\ell(x))$ and $\hat U(s)=o(s^{-\rho}\ell(1/s))$.

## Expansion

The Abelian direction is a dominated-convergence computation using Potter's bounds. For the Tauberian direction let $\mu_t$ be the measure on $[0,\infty)$ with distribution function $U(tx)/(t^\rho\ell(t))$; its Laplace transform $\hat U(s/t)/(t^\rho\ell(t))$ converges to $c\,s^{-\rho}$ for every $s>0$. By the continuity theorem for Laplace transforms of locally finite measures, $\mu_t$ converges vaguely to the measure with transform $c\,s^{-\rho}$: this is $c\,x^{\rho-1}dx/\Gamma(\rho)$ if $\rho>0$, the point mass $c\,\delta_0$ if $\rho=0$, and the zero measure if $c=0$. Since the limit has no atoms in $(0,\infty)$, the cumulative masses $\mu_t([0,x])=U(tx)/(t^\rho\ell(t))$ converge at every $x>0$ to $c\,x^\rho/\Gamma(1+\rho)$. Pages needed: Potter's bounds and the continuity theorem for Laplace transforms of locally finite measures.

## Depends on

- [Slowly varying function](../regular-variation/is-slowly-varying.md)

## Proof depends on

- [Slowly varying function](../regular-variation/is-slowly-varying.md)
- [Potter's bound](../regular-variation/potter-upper.md)
- [Uniform convergence theorem for regularly varying functions](uniform-convergence-theorem-for-regular-variation.md)

## Sources

- N. H. Bingham, C. M. Goldie and J. L. Teugels, Regular Variation, Encyclopedia of Mathematics and its Applications 27, Cambridge University Press (1987), Chapter 1 (Karamata Theory), Theorem 1.7.1, <https://doi.org/10.1017/CBO9780511721434>
