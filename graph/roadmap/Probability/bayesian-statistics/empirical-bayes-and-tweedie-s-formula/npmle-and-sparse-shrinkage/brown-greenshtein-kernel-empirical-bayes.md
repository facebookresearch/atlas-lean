# Brown-Greenshtein nonparametric empirical Bayes for normal means

In the Gaussian compound decision problem, a Tweedie rule built from a normal-kernel density estimate with bandwidth shrinking at a suitable rate, and truncated, asymptotically matches the risk of the best simple symmetric rule whenever that oracle risk grows polynomially.

**Theorem (after Brown–Greenshtein; score coefficient $v$).** For each $n$ observe independent $Y_j\sim N(\mu_{nj},1)$, $j\le n$, where $|\mu_{nj}|<C_n$ for all $j$ and $C_n=o(n^{\varepsilon})$ for every $\varepsilon>0$. For a bandwidth $h>0$ let

$$
\hat g_h(y)=\frac1{nh}\sum_{i=1}^n\varphi\Bigl(\frac{y-Y_i}{h}\Bigr),\qquad \hat\delta_v(y)=y+v\,\frac{\hat g_h'(y)}{\hat g_h(y)},\qquad v=1+h^2,
$$

where $\varphi$ is the standard normal density, and let the truncated rule be $\hat\delta^t_v(y)=\operatorname{sign}(\hat\delta_v(y))\min\{C_n,|\hat\delta_v(y)|\}$; write $\hat\Delta^t_v=(\hat\delta^t_v(Y_1),\dots,\hat\delta^t_v(Y_n))$. Let $R(\mu_n,\Delta)=E\sum_{j=1}^n(\Delta_j-\mu_{nj})^2$ be the total risk and $\Delta^*_{\mu_n}$ the best simple symmetric (separable, coordinatewise identical) rule for $\mu_n$. Let $v=v_n>1$ with $v_n\to1$ satisfy

$$
\frac1{v-1}=o(n^{\varepsilon'})\ \text{for every }\varepsilon'>0,\qquad \log n=o\Bigl(\frac1{v-1}\Bigr),
$$

and assume $R(\mu_n,\Delta^*_{\mu_n})>n^{\varepsilon}$ for some $\varepsilon>0$ and all $n>n_0$. Then

$$
\limsup_{n\to\infty}\frac{R(\mu_n,\hat\Delta^t_v)}{R(\mu_n,\Delta^*_{\mu_n})}=1 .
$$

Since $E\,\hat g_h(y)$ is the mixture of $N(\mu_{nj},1+h^2)$ densities, $\hat\delta_v$ estimates a Tweedie rule at noise variance $v$, which tends to the variance-one oracle as $v\to1$. The coefficient $v$ in $\hat\delta_v$ is that of the variance-$v$ Bayes rule. It is a correction made here: the source prints the coefficient $1$ (its equations (17) and (22)), and with that coefficient the ratio can diverge. For $\lfloor\sqrt n\rfloor$ means equal to $1$, all others $0$, $C_n=2$ and $h=1/\log n$, the oracle risk is of order $\sqrt n$, while on observations $Y_j\in[1,2]$ with mean $0$ the estimated score is $-Y_j/v+o_P(h^2)$, so that the rule with coefficient $1$ has risk at least of order $n/\log^4n$. The statement with coefficient $v$ needs its own proof, along the lines below. The polynomial oracle-risk condition excludes, for example, $\mu_n=0$, where the oracle risk is zero.

## Expansion

Identify $E\hat g_h$ and $E\hat g_h'$ with the variance-$v$ mixture density of the empirical distribution of $\mu_n$ and its derivative, and relate the variance-$v$ Tweedie rule to the variance-one oracle, which is the Bayes rule for the empirical distribution of the means. Bound the deviations of $\hat g_h$ and $\hat g_h'$ from their means uniformly on a growing interval by Bernstein-type inequalities, using $\log n=o(1/(v-1))$ to make the absolute error of the score $\hat g_h'/\hat g_h$ small where the mixture is not too small. Control the remaining region, where the density estimate is unreliable, through the truncation at $C_n$ and the bound $C_n=o(n^\varepsilon)$, and compare the resulting excess risk with the oracle risk using $R(\mu_n,\Delta^*_{\mu_n})>n^\varepsilon$ and $1/(v-1)=o(n^{\varepsilon'})$. All these steps have to be carried out with the score coefficient $v$; the source's argument cannot be quoted for them.

## Depends on

- [Tweedie's formula](../gaussian-posterior-mean-eq-add-mul-deriv.md)

## Proof depends on

- [Tweedie's formula](../gaussian-posterior-mean-eq-add-mul-deriv.md)
- [Marginal density of a Gaussian location mixture](../gaussian-mixture-density.md)

## Sources

- L. D. Brown and E. Greenshtein, *Nonparametric empirical Bayes and compound decision approaches to estimation of a high-dimensional vector of normal means*, Annals of Statistics 37(4) (2009), 1685–1704, equations (17)–(31) and Theorem 1, <https://doi.org/10.1214/08-AOS630>.
