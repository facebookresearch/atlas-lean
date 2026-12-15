# Bleher–Sinai critical point with a Gaussian limit for asymptotically hierarchical models

For Dyson's form of an asymptotically hierarchical model with $c > \sqrt 2$ whose mean-spin densities at a large level $n_0$ are close enough to the Gaussian fixed point, there is exactly one critical inverse temperature in the given interval, and there the normalized mean spin has a Gaussian limit law.

**Setting.** Let $\sqrt 2 < c < 2$, $r = 2$ and $Q(t_1, t_2) = c\bigl(\frac{t_1 + t_2}{2}\bigr)^2$, the case $g = c$, $h = 0$ of the [main integral equation of hierarchical models](hierarchical-main-integral-equation-and-thermodynamic-stability.md). Consider an asymptotically hierarchical model with this form: an integer $n_0$, an interval of inverse temperatures and even initial distributions $g_{n_0}(t; \beta)$ of the mean spin of $2^{n_0}$ spins $\pm 1$, extended for $n > n_0$ by the hierarchical recursion

$$
g_n(t; \beta) = L_n(\beta) \sum_{(t_1 + t_2)/2 = t} \exp\bigl(\beta c^{n-1} Q(t_1, t_2)\bigr)\, g_{n-1}(t_1; \beta)\, g_{n-1}(t_2; \beta).
$$

Write $\mathrm{Prob}_n\{\,\cdot\,; \beta\}$ for the law $g_n(\cdot\,; \beta)$ of the mean spin $s_{n,0}$, and $f_n(z; \beta) = g_n(z c^{-n/2}; \beta)$. Put

$$
a_0(\beta) = \frac{c\beta}{2 - c}, \qquad \gamma(\beta) = 2a_0(\beta)\Bigl(1 - \frac1c\Bigr),
$$

$$
G_4(z; \gamma) = \sqrt[4]{\frac{\gamma}{\pi}}\; \frac{\sqrt{4!}}{2^2} \sum_{j=0}^{2} \frac{(-1)^{2-j} (2\sqrt\gamma\, z)^{2j}}{(2j)!\,(2-j)!}.
$$

*Condition 1:* $c > \sqrt 2$.

*Condition 2:* there are numbers $0 < \rho, q, \xi < 1$, depending only on $c$, with

$$
\frac{2}{c^2} < \rho < 1; \qquad \frac{2^{1/2}}{c^{13/4}},\ \frac{4}{c^4} < q < \frac{2}{c^2}; \qquad c^{-1/3},\ q^{1/4},\ \frac{q c^2}{2} < \xi < 1;
$$

an integer $n_0 \ge \bar n(c)$, where $\bar n(c)$ is a threshold depending only on $c$ that the source does not give explicitly, an interval of inverse temperatures $\boldsymbol\beta_{n_0} = [\beta^-_{n_0}, \beta^+_{n_0}]$, a differentiable function $b(\beta)$ on it and a number $d > 0$ with $3 < d_1^2$ for $d_1 = d(\sqrt c - 1)/(2\sqrt c)$, such that

- a1) $b(\beta^-_{n_0}) = -\bigl(\frac c2 \rho\bigr)^{n_0}$, $b(\beta^+_{n_0}) = \bigl(\frac c2 \rho\bigr)^{n_0}$ and $|b(\beta)| < \bigl(\frac c2 \rho\bigr)^{n_0}$ for $\beta \in (\beta^-_{n_0}, \beta^+_{n_0})$;

- a2) for each $\beta \in \boldsymbol\beta_{n_0}$,

    $$f_{n_0}(z; \beta) = L_{n_0}(\beta) \exp\Bigl(-\Bigl(a_0(\beta) + \Bigl(\frac 2c\Bigr)^{n_0} b(\beta)\Bigr) z^2\Bigr)\bigl(1 + q_{n_0}(z; \beta)\bigr)$$

    with $L_{n_0}(\beta)$ a factor constant in $z$, where

    - a2′) for $|z| \le d\sqrt{n_0}/\sqrt{a_0}$, $q_{n_0}(z; \beta) = \delta_{n_0}(\beta)\, G_4(z; \gamma(\beta)) + R_{n_0}(z; \beta)$ with $\delta_{n_0}$ and $R_{n_0}$ differentiable in $\beta$, $|R_{n_0}(z; \beta)| \le q^{n_0} \le -\delta_{n_0} \xi^{n_0}$ and $-\delta_{n_0} \le q^{n_0/2} \xi^{n_0}$;

    - a2″) for $|z| > d\sqrt{n_0}/\sqrt{a_0}$, $0 \le 1 + q_{n_0}(z; \beta) \le \exp(-\nu_{n_0} z^4)$ with $0 < \nu_{n_0} < -0.1\, \delta_{n_0}$.

**Theorem (Bleher–Sinai, 1973, Theorem 1).** If Conditions 1 and 2 hold, there is one and only one $\beta_{cr} \in \boldsymbol\beta_{n_0}$ for which, for some $\sigma > 0$ and all $t_1 < t_2$,

$$
\lim_{n \to \infty} \mathrm{Prob}_n\bigl\{t_1 < s_{n,0}\, c^{n/2} < t_2; \beta_{cr}\bigr\} = \frac{1}{\sqrt{2\pi\sigma}} \int_{t_1}^{t_2} e^{-u^2/(2\sigma)}\, du.
$$

## Depends on

- [Main integral equation of hierarchical models and thermodynamically stable solutions](hierarchical-main-integral-equation-and-thermodynamic-stability.md): asymptotically hierarchical models and their recursion
- [Gaussian solution of the main integral equation of hierarchical models](hierarchical-gaussian-solution.md): the Gaussian fixed point $\exp(-a_0(\beta) z^2)$

## Proof depends on

- [Gaussian solution of the main integral equation of hierarchical models](hierarchical-gaussian-solution.md): the Gaussian fixed point around which $f_n$ is expanded

## Expansion

Break into, following §4 of the source: a sequence of embedded segments $\boldsymbol\beta_n = [\beta^-_n, \beta^+_n]$ and differentiable functions $b_n(\beta)$ for which $f_n(z; \beta)$ keeps the form of a2) with estimates on $L_n$, $b_n$ and $q_n$ (the source's properties 1), 2), 3) and 1), 2′), 3)); Lemmas 1–3, which propagate these estimates from level $n$ to level $n + 1$; and $\beta_{cr} = \bigcap_n \boldsymbol\beta_n$, at which $f_n(z; \beta_{cr})$ converges to a Gaussian.

## Remarks

The source's claims beyond the statement above. "We shall consider only the case $r = 2$ and $Q(z_1, z_2) = c\bigl(\frac{z_1 + z_2}{2}\bigr)^2$. The generalization to other cases is straight-forward." (§4). "The number $n_0 = n_0(c, Q)$ depends only on the constant $c$ and the quadratic form $Q$. Its exact value is defined by some number (near ten) of inequalities appearing during the proof. Therefore we shall not give its explicit expression here." (§2). "The proof of Theorem 1 below shows that the Condition 2 is stable in the sense that it is fulfilled for $n > n_0$ if it is fulfilled for $n = n_0$." (§2). "Theorem 1 shows that for $\beta = \beta_{cr}$ the mean spin $s_{n,0}$ has gaussian distribution with non-usual normalization." (§2). "The case $T = T_{cr}$ was considered by both authors. The cases $T < T_{cr}$, $T > T_{cr}$ were considered by the first author." (introduction). "Proofs of Theorems 2, 3 will be published in another paper." (§4).

## Sources

- P. M. Bleher and Ya. G. Sinai, "Investigation of the critical point in models of the type of Dyson's hierarchical models", *Communications in Mathematical Physics* 33 (1973), 23–42, [doi:10.1007/BF01645604](https://doi.org/10.1007/BF01645604): §2 (the recursion (1), the Gaussian fixed point, Conditions 1 and 2 with (4), and Theorem 1, pp. 25–28) and §4 (proof of Theorem 1, for the case of this page, p. 31). The source states Conditions 1–2 and Theorems 1–3 for every $r$ and every form $Q_r$ with $h + g > 0$, $rg + ch > 0$; its Theorems 2 and 3 concern $\beta < \beta_{cr}$ and $\beta > \beta_{cr}$ in the interval. It writes $\gamma(\beta) = \zeta(\beta)(1 - 1/c)$ with $\zeta(\beta) = (h\beta - a_0(\beta) r)/(r - 1)$, which is negative; the weight for which $G_4(\,\cdot\,; \gamma)$ is a Hermite polynomial of the linearization, and for which its square roots are real, is $-\zeta(\beta)(1 - 1/c)$, the $\gamma(\beta)$ above.
