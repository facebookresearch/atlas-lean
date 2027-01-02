# Stone's optimal rates of convergence for nonparametric regression

For regression functions on the unit cube with smoothness $p$ in $d$ variables, no estimator converges faster than $n^{-(p-k)/(2p+d)}$ for the $k$-th derivatives, up to a logarithm in sup norm, and local polynomial estimators achieve these optimal rates.

**Theorem (Stone).** Let $d \ge 1$, $U = [0,1]^d$ and let $(X_i, Y_i)$, $i = 1, \dots, n$, be i.i.d. with $X$ having a density on $U$ bounded away from zero and infinity and, given $X = x$, $Y \sim N(\theta(x), \sigma^2(x))$ with $\sigma^2$ measurable and bounded away from zero and infinity. Write $p = s + \gamma$ with an integer $s \ge 0$ and $\gamma \in (0, 1]$, and let $\Theta = \Theta_{p,M}$, $M > 0$, be the class of functions $\theta$ on $U$ that are $s$ times continuously differentiable with $|D^\alpha\theta| \le M$ for $|\alpha| \le s$ and $|D^\alpha\theta(x) - D^\alpha\theta(y)| \le M\|x - y\|^\gamma$ for $|\alpha| = s$. Fix a multi-index $\alpha$ with $k = |\alpha| < p$, set $T\theta = D^\alpha\theta$ and $r = (p - k)/(2p + d)$. Then for $0 < q < \infty$, with $\|\cdot\|_q$ the $L^q(U)$ norm (a quasi-norm for $q < 1$),

$$
\lim_{c \to 0}\liminf_{n} \inf_{\hat T_n}\sup_{\theta \in \Theta}\mathbb{P}_\theta\bigl(\|\hat T_n - T\theta\|_q > c\, n^{-r}\bigr) = 1, \qquad \lim_{c \to \infty}\limsup_{n} \sup_{\theta \in \Theta}\mathbb{P}_\theta\bigl(\|\hat T_n^\ast - T\theta\|_q > c\, n^{-r}\bigr) = 0
$$

for a suitable local polynomial estimator $\hat T_n^\ast$; for $q = \infty$ the same holds with $n^{-r}$ replaced by $(n/\log n)^{-r}$.

## Expansion

The node needs: lower bounds by placing $\asymp h^{-d}$ disjoint smooth bumps of height $\asymp h^{p}$ on a grid of cubes of side $h \asymp n^{-1/(2p+d)}$ (respectively $(n/\log n)^{-1/(2p+d)}$ for the sup norm) and controlling Kullback–Leibler divergences between the induced observation laws, then applying Assouad's lemma for $L^q$ and Fano's inequality with a packing set for the sup norm, which costs the logarithm; and upper bounds via local polynomial regression of degree $s$ with bandwidth $h$, whose bias is $O(h^{p-k})$ uniformly by Taylor's theorem with Hölder remainder and whose stochastic error is $O_P((nh^{d+2k})^{-1/2})$, uniformly up to a $\sqrt{\log n}$ factor, using that every cube of side $h$ in $U = [0,1]^d$ carries design mass of order $h^d$. The regularity of the domain is essential: on irregular compact sets small components may receive no data.

## Depends on

- [Fano minimax lower bound for estimation over a separated packing](../../statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)
- [Mean-squared-error consistency of the kernel density estimator](../../nonparametric-survival/kernel-bias/kernel-density-estimation/kde-mse-tends-to-zero.md)

## Proof depends on

- [Fano minimax lower bound for estimation over a separated packing](../../statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)
- [Mean-squared-error consistency of the kernel density estimator](../../nonparametric-survival/kernel-bias/kernel-density-estimation/kde-mse-tends-to-zero.md)
- [Le Cam's two-point bound](../../statistical-estimation/minimax-lower-bounds/lecam-two-point.md)

## Sources

- C. J. Stone, "Optimal rates of convergence for nonparametric estimators", *The Annals of Statistics*, 1980, Theorem 1, <https://doi.org/10.1214/aos/1176345206>.
- C. J. Stone, "Optimal global rates of convergence for nonparametric regression", *The Annals of Statistics*, 1982, Theorem 1, <https://doi.org/10.1214/aos/1176345969>.
