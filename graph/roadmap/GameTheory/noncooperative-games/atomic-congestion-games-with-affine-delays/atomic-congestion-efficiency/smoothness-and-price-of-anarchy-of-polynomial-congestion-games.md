# Smoothness of polynomial congestion games

Let $d \ge 1$ be an integer and let $\varphi > 1$ satisfy $\varphi^{d+1} = (1 + \varphi)^d$. Consider an unweighted atomic [congestion game](../../potential-games/congestion-game.md) with finitely many players and finitely many resources, in which every resource $e$ has a polynomial delay $d_e(n) = \sum_{j=0}^d a_{e,j} n^j$ of degree at most $d$ with nonnegative coefficients $a_{e,j} \ge 0$. Then its cost game is [$(\lambda, \mu)$-smooth](../../no-regret-dynamics/is-smooth.md) with

$$\mu = \mu_d(\varphi) = \frac{d}{d+1} \cdot \frac{\varphi}{1 + \varphi}, \qquad \lambda = \lambda_d(\varphi) = \bigl(1 - \mu_d(\varphi)\bigr)\, \varphi^{d+1},$$

the [incumbent coefficient](../smooth-mu.md) and the [comparison coefficient](../smooth-lambda.md).

## Remarks

The source's claims beyond the statement above. For polynomial delays with nonnegative coefficients, Aland, Dumrauf, Gairing, Monien and Schoppmann use the root defined in §2 and the comparison inequality in §1, (1), to bound the price of anarchy of weighted games by $\varphi^{d+1}$ (Theorem 3). The linked theorem above establishes smoothness for unweighted games. Roughgarden explains how smoothness bounds extend to outcomes of no-regret learning (Abstract).

## Sources

- S. Aland, D. Dumrauf, M. Gairing, B. Monien and F. Schoppmann, "Exact price of anarchy for polynomial congestion games", *STACS 2006*, LNCS 3884, Springer, 2006, 218–229, doi:[10.1007/11672142_17](https://doi.org/10.1007/11672142_17); author version at <https://cgi.csc.liv.ac.uk/~gairing/publications/2006-stacs.pdf>: Section 1 (inequality (1)), Section 2 (the number $\Phi_d$) and Theorem 3.
- T. Roughgarden, "Intrinsic robustness of the price of anarchy", *Journal of the ACM* 62(5) (2015), Article 32, doi:[10.1145/2806883](https://doi.org/10.1145/2806883); author version at <https://theory.stanford.edu/~tim/papers/robust.pdf>: Abstract, Definition 2.1 (smooth games) and Theorem 3.2 (the extension theorem).
