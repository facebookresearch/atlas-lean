# Roberts' interpersonal comparability theorem

The kind of interpersonal comparability allowed fixes the shape of continuous Paretian social welfare orderings: comparability of utility units only forces weighted utilitarianism, while ratio-scale comparability forces homothetic orderings.

**Setting.** Let $n\ge 2$ and let $R$ be a complete preorder on a utility domain $D\subseteq\mathbb{R}^n$ (a welfarist social welfare ordering), continuous (upper and lower contour sets closed in $D$) and weakly Paretian ($u_i>v_i$ for all $i$ implies $u\,P\,v$).

- Cardinal unit comparability on $D=\mathbb{R}^n$: $u\,R\,v\iff (a_i+bu_i)_i\,R\,(a_i+bv_i)_i$ for all $a\in\mathbb{R}^n$ and common $b>0$.
- Ratio-scale full comparability on $D=\mathbb{R}^n_{++}$: $u\,R\,v\iff bu\,R\,bv$ for all $b>0$.

**Theorem (Roberts 1980).**

- Under cardinal unit comparability there are weights $w\in\mathbb{R}^n_{\ge 0}\setminus\{0\}$, all equal when $R$ is also anonymous (utilitarianism), with

    $$
    u\,R\,v\iff \sum_{i=1}^n w_iu_i\ \ge\ \sum_{i=1}^n w_iv_i .
    $$

- Under ratio-scale full comparability, $R$ is represented by a continuous function $W:\mathbb{R}^n_{++}\to\mathbb{R}$, homogeneous of degree one and increasing along strictly larger vectors.

**Conventions.** Weights are determined up to a positive factor. Adding anonymity, strong Pareto and separability (for $n\ge 3$) to the ratio-scale case leads to the familiar power-mean forms $(\tfrac1n\sum u_i^r)^{1/r}$, $r\neq0$, and the geometric mean.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Under unit comparability, show that the indifference relation is translation invariant, so that its classes are translates of one another, and that the strict upper contour set of $0$ is a convex cone; separate it from its complement to obtain a linear representation.
- Use weak Pareto to show the weights are nonnegative and not all zero.
- Under ratio-scale comparability, define $W(u)$ as the scalar $t$ with $u$ indifferent to $t\mathbf{1}$, which exists by continuity and weak Pareto, and check homogeneity.

## Sources

- Roberts, K. W. S. (1980). [Interpersonal Comparability and Social Choice Theory](https://doi.org/10.2307/2297002). The Review of Economic Studies 47, 421.
