# Jeffreys' prior is asymptotically least favourable under entropy risk

On a compact set of parameters of a regular exponential family, with nonempty interior and boundary of measure zero, Jeffreys' prior asymptotically attains the capacity, the maximal mutual information between parameter and data, and its Bayes mixture has the same asymptotic redundancy at every parameter bounded away from the boundary.

**Theorem (Clarke–Barron; exponential-family case).** Let $p_\theta(x)=\exp(\theta\cdot T(x)-M(\theta))$, $\theta\in\Theta$, be a minimal natural exponential family on $\mathbb{R}^d$ with respect to a $\sigma$-finite measure, with $\Theta$ open, so that $I(\theta)=\nabla^2M(\theta)$ is positive definite. Let $K\subset\Theta$ be compact with nonempty interior and boundary of Lebesgue measure zero, $c_K=\int_K\sqrt{\det I(\theta)}\,d\theta$, and $w_J=\sqrt{\det I}/c_K$ the Jeffreys prior on $K$, with Bayes mixture $M_n^J$. For a prior $w$ on $K$ let $I_w(\Theta;X^n)=\int D(P_\theta^n\|M_n^w)w(d\theta)$ be the mutual information. Then:

1. (Capacity) $\sup_wI_w(\Theta;X^n)=\frac d2\log\frac n{2\pi e}+\log c_K+o(1)$, the supremum over all priors on $K$;
2. (Jeffreys is asymptotically least favourable) $I_{w_J}(\Theta;X^n)=\frac d2\log\frac n{2\pi e}+\log c_K+o(1)$;
3. (Pointwise redundancy away from the boundary) for every nonempty compact $K'$ contained in the interior of $K$, $\sup_{\theta\in K'}D(P_\theta^n\|M_n^J)=\frac d2\log\frac n{2\pi e}+\log c_K+o(1)$.

Part 3 concerns parameters at a fixed positive distance from $\partial K$. It does not give minimaxity of $M_n^J$ over all of $K$: for normal location on $K=[0,1]$, a parameter at the boundary loses a factor comparable to $\Phi(Z)$ with $Z\sim N(0,1)$ inside the mixture, a nonvanishing penalty, and parameters within $O(n^{-1/2})$ of the boundary behave similarly. Asymptotically minimax codes over $K$ use priors modified near the boundary.

## Expansion

Combine the Clarke–Barron expansion, uniform on compact subsets of the interior, with integration against $w_J$: the term $\frac12\log\det I(\theta)-\log w_J(\theta)$ equals $\log c_K$ for every $\theta$, so $D(P_\theta^n\|M_n^J)$ is asymptotically constant away from the boundary, which gives part 3 and, after controlling a boundary layer of vanishing $w_J$-mass, part 2. For the upper bound in part 1, bound $I_w\le\inf_Q\sup_{\theta\in K}D(P_\theta^n\|Q)$ and use a mixture of $w_J$ on a slightly larger compact set to bound the minimax redundancy over $K$ by $\frac d2\log\frac n{2\pi e}+\log c_K+o(1)$.

## Depends on

- [Clarke-Barron asymptotics of the relative entropy of Bayes mixtures](clarke-barron-asymptotics-of-bayes-mixtures.md)

## Proof depends on

- [Clarke-Barron asymptotics of the relative entropy of Bayes mixtures](clarke-barron-asymptotics-of-bayes-mixtures.md)

## Sources

- B. S. Clarke and A. R. Barron, *Jeffreys' prior is asymptotically least favorable under entropy risk*, Journal of Statistical Planning and Inference 41(1) (1994), 37–60, <https://doi.org/10.1016/0378-3758(94)90153-8>.
- J. M. Bernardo, *Reference posterior distributions for Bayesian inference*, Journal of the Royal Statistical Society Series B 41(2) (1979), 113–128, <https://doi.org/10.1111/j.2517-6161.1979.tb01066.x>.
