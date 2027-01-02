# Bound on the Itô correction for the Yamada–Watanabe smoothed difference

**Lemma (Yamada and Watanabe, Theorem 1, proof, pp. 165–166, term $I_3$).** Let $X$ and $Y$ solve the scalar equation $dU_s=b(U_s)\,ds+\sigma(U_s)\,dB_s$ on the same filtered probability space, with the same Brownian motion $B$ and the same initial value almost surely. Suppose $|\sigma(x)-\sigma(y)|\le h(|x-y|)$ for all $x,y\in\mathbb R$, where $h$ is continuous and strictly increasing on $[0,\infty)$, $h(0)=0$, $h(u)>0$ for $u>0$, and $\int_0^1 h(u)^{-2}\,du=\infty$. For an integer $k\ge1$, write $\varphi_k$ here for the even function denoted by $\varphi_{k-1}$ in [Yamada–Watanabe approximating functions](yamada-watanabe-approximating-functions-determin.md) for $h$. Its second derivative vanishes outside $a_k<|z|<a_{k-1}$ and satisfies $0\le\varphi_k''(z)\le 2/(k h(|z|)^2)$ inside that interval, where $a_0=1$ and $\int_{a_k}^{a_{k-1}}h(u)^{-2}\,du=k$.

For each $t\ge0$, the second-order term in Itô’s formula for $\varphi_k(X_t-Y_t)$ satisfies, almost surely,

$$0\le \frac12\int_0^t\varphi_k''(X_s-Y_s)\bigl(\sigma(X_s)-\sigma(Y_s)\bigr)^2\,ds\le\frac{t}{k}.$$

Indeed, the integrand including the factor $1/2$ is zero off the indicated interval for $|X_s-Y_s|$. Inside the interval, the squared coefficient difference is at most $h(|X_s-Y_s|)^2$, which cancels the denominator in the bound on $\varphi_k''$ and leaves the bound $1/k$.

## Depends on

- [Yamada–Watanabe approximating functions](yamada-watanabe-approximating-functions-determin.md)

## Proof depends on

- [Ito formula for Ito processes (time-dependent, localized)](../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)

## Sources

- T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential equations*, J. Math. Kyoto Univ. 11 (1971), 155–167, Theorem 1, condition (i) on p. 164 and proof on pp. 165–166 (construction of $\varphi_k$ and estimate of $I_3$). <https://doi.org/10.1215/kjm/1250523691>.
