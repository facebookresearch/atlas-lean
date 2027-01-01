# Generalized Lorenz curve

The generalized Lorenz curve of an income distribution plots, for each population share, the total income of the poorest share divided by population size; when mean income is positive, it is the ordinary Lorenz curve scaled by mean income.

**Setting.** Let $F$ be a distribution function on $[0,\infty)$ with finite mean $\mu(F)=\int_0^\infty y\,dF(y)$, and quantile function $F^{-1}(t)=\inf\{y\ge 0: F(y)\ge t\}$ for $t\in(0,1]$.

**Definition (generalized Lorenz curve).** For $p\in[0,1]$,

$$
GL_F(p)=\int_0^p F^{-1}(t)\,dt .
$$

For a finite vector $x\in\mathbb{R}^n_{\ge 0}$ with sorted components $x_{(1)}\le\dots\le x_{(n)}$ this gives, at the points $p=k/n$,

$$
GL_x\!\left(\tfrac{k}{n}\right)=\frac{1}{n}\sum_{j=1}^k x_{(j)},\qquad k=0,1,\dots,n,
$$

with linear interpolation in between.

**Conventions.** $GL_F(0)=0$, $GL_F(1)=\mu(F)$, and $GL_F$ is continuous, nondecreasing and convex. When $\mu(F)>0$ the ordinary Lorenz curve is $L_F(p)=GL_F(p)/\mu(F)$; the positive-mean condition is needed only for this quotient. Distribution $F$ generalized-Lorenz dominates $G$ if $GL_F(p)\ge GL_G(p)$ for all $p\in[0,1]$; distributions with different population sizes are compared through this quantile form.

## Depends on

None.

## Proof depends on

None.

## Sources

- Shorrocks, A. F. (1983). [Ranking Income Distributions](https://doi.org/10.2307/2554117). Economica 50, 3.
