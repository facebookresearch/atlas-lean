# Kaneko-Nakamura Nash social welfare function

Measuring each person's utility gain over a common worst reference outcome, the continuous, Paretian, anonymous social orderings that ignore each person's utility origin and scale are exactly those ranking outcomes by the product of gains.

**Setting.** There are $n\ge 2$ individuals with von Neumann-Morgenstern utilities $u_i$ over social alternatives, and a reference alternative $x_0$ (for example, the worst outcome) with $u_i(x)>u_i(x_0)$ for every other alternative $x$ under consideration. Utility gains are $v_i(x)=u_i(x)-u_i(x_0)>0$. A welfarist social ordering is a complete preorder $R$ on $\mathbb{R}^n_{>0}$, applied to gain vectors, satisfying:

- Continuity: upper and lower contour sets are closed in $\mathbb{R}^n_{>0}$.
- Weak Pareto: $v_i>w_i$ for all $i$ implies $v\,P\,w$.
- Anonymity: permuting coordinates leaves $R$ unchanged.
- Independence of individual scales: $v\,R\,w\iff (\lambda_iv_i)_i\,R\,(\lambda_iw_i)_i$ for all $\lambda\in\mathbb{R}^n_{>0}$; measuring gains from $u_i(x_0)$ already removes individual origins.

**Theorem (Kaneko and Nakamura 1979, welfarist form).** $R$ satisfies these conditions if and only if

$$
v\,R\,w\iff \prod_{i=1}^n v_i\ \ge\ \prod_{i=1}^n w_i .
$$

Without anonymity, the orderings are the weighted products $\prod_i v_i^{\theta_i}$ with $\theta\in\mathbb{R}^n_{\ge 0}\setminus\{0\}$.

**Conventions.** Strict positivity of gains makes logarithms and products well defined. The original axiomatization works directly with lotteries over alternatives and an independence condition; the welfarist form isolates its invariance content.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Take logarithms: the induced ordering of $\mathbb{R}^n$ is invariant under all coordinatewise translations, so it is determined by the set $C=\{d: d\ \text{weakly preferred to}\ 0\}$.
- Show $C$ is closed under addition and positive scaling, closed by continuity, and satisfies $C\cup(-C)=\mathbb{R}^n$, hence is a closed half-space $\{d:\theta\cdot d\ge 0\}$.
- Weak Pareto gives $\theta\ge 0$, $\theta\neq 0$; anonymity gives equal weights, yielding the product.

## Sources

- Kaneko, M., Nakamura, K. (1979). [The Nash Social Welfare Function](https://doi.org/10.2307/1914191). Econometrica 47, 423-435.
