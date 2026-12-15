# Bleher–Sinai critical point with a Gaussian limit for asymptotically hierarchical models

For an asymptotically hierarchical model with $r = 2$ and $c > \sqrt 2$ whose block-spin densities at a large level $n_0$ are close enough to the Gaussian fixed point, there is exactly one critical inverse temperature in the given interval, and there the normalized mean spin has a Gaussian limit law.

**Setting.** Let $1 < c < 2$ and let $Q(t_1, t_2) = g\bigl(\frac{t_1 + t_2}{2}\bigr)^2 + h\,\frac{t_1^2 + t_2^2}{2}$ with $g + h > 0$ and $2g + ch > 0$. Let $V_{n,0}$ consist of $2^n$ points, divided into the two halves $V_{n-1, 1}$ and $V_{n-1, 2}$, these into halves, and so on, with spins $s_x \in \{-1, +1\}$, $x \in V_{n,0}$. An *asymptotically hierarchical model* is given by an integer $n_0$ and, for $n > n_0$, the Hamiltonian

$$
H_n = -\sum_{i=1}^{2^{n - n_0}} H_{n_0}(S_{n_0, i}) - \sum_{p = n_0 + 1}^{n} c^p \sum_{V_{p-1, i_1} \cup V_{p-1, i_2} = V_{p, i}} Q(s_{i_1}, s_{i_2}),
$$

where $S_{n_0, i}$ is the configuration of spins in the $i$-th block $V_{n_0, i}$ of $2^{n_0}$ points, $H_{n_0}$ is an arbitrary Hamiltonian on $2^{n_0}$ points with $H_{n_0}(S) = H_{n_0}(-S)$, and $s_{i_1}$, $s_{i_2}$ are the mean spins of the two halves of a block $V_{p, i}$. Let $s_{n,0}$ be the mean spin in $V_{n,0}$, $\mathrm{Prob}_n(\,\cdot\,; \beta)$ the Gibbs distribution in $V_{n,0}$ with parameter $\beta$ and zero magnetic field, $g_n(s; \beta) = \mathrm{Prob}_n(s_{n,0} = s; \beta)$ and $f_n(z; \beta) = g_n(z c^{-n/2}; \beta)$. Put

$$
a_0(\beta) = \frac{g + h}{2 - c}\,\beta, \qquad \zeta(\beta) = h\beta - 2 a_0(\beta), \qquad \gamma(\beta) = \zeta(\beta)\Bigl(1 - \frac1c\Bigr),
$$

$$
G_4(z; \gamma) = \sqrt[4]{\frac{\gamma}{\pi}}\; \frac{\sqrt{4!}}{2^2} \sum_{j=0}^{2} \frac{(-1)^{2-j} (2\sqrt\gamma\, z)^{2j}}{(2j)!\,(2-j)!}.
$$

*Condition 1:* $c > \sqrt 2$.

*Condition 2:* there are numbers $0 < \rho, q, \xi < 1$, depending only on $c$, with

$$
\frac{2}{c^2} < \rho < 1; \qquad \frac{2^{1/2}}{c^{13/4}},\ \frac{4}{c^4} < q < \frac{2}{c^2}; \qquad c^{-1/3},\ q^{1/4},\ \frac{q c^2}{2} < \xi < 1;
$$

a number $n_0$, an interval of inverse temperatures $\boldsymbol\beta_{n_0} = [\beta^-_{n_0}, \beta^+_{n_0}]$, a differentiable function $b(\beta)$ on it and a number $d > 0$ with $3 < d_1^2$ for $d_1 = d(\sqrt c - 1)/(2\sqrt c)$, such that

- a1) $b(\beta^-_{n_0}) = -\bigl(\frac c2 \rho\bigr)^{n_0}$, $b(\beta^+_{n_0}) = \bigl(\frac c2 \rho\bigr)^{n_0}$ and $|b(\beta)| < \bigl(\frac c2 \rho\bigr)^{n_0}$ for $\beta \in (\beta^-_{n_0}, \beta^+_{n_0})$;
- a2) for each $\beta \in \boldsymbol\beta_{n_0}$,

$$
f_{n_0}(z; \beta) = L_{n_0}(\beta) \exp\Bigl(-\Bigl(a_0(\beta) + \Bigl(\frac 2c\Bigr)^{n_0} b(\beta)\Bigr) z^2\Bigr)\bigl(1 + q_{n_0}(z; \beta)\bigr)
$$

with $L_{n_0}(\beta)$ a factor constant in $z$, where
  - a2′) for $|z| \le d\sqrt{n_0}/\sqrt{a_0}$, $q_{n_0}(z; \beta) = \delta_{n_0}(\beta)\, G_4(z; \gamma(\beta)) + R_{n_0}(z; \beta)$ with $\delta_{n_0}$ and $R_{n_0}$ differentiable in $\beta$, $|R_{n_0}(z; \beta)| \le q^{n_0} \le -\delta_{n_0} \xi^{n_0}$ and $-\delta_{n_0} \le q^{n_0/2} \xi^{n_0}$;
  - a2″) for $|z| > d\sqrt{n_0}/\sqrt{a_0}$, $0 \le 1 + q_{n_0}(z; \beta) \le \exp(-\nu_{n_0} z^4)$ with $0 < \nu_{n_0} < -0.1\, \delta_{n_0}$.

**Theorem (Bleher–Sinai, 1973, Theorem 1).** If Conditions 1 and 2 hold, there is one and only one $\beta_{cr} \in \boldsymbol\beta_{n_0}$ for which, for some $\sigma > 0$ and all $t_1 < t_2$,

$$
\lim_{n \to \infty} \mathrm{Prob}_n\bigl\{t_1 < s_{n,0}\, c^{n/2} < t_2; \beta_{cr}\bigr\} = \frac{1}{\sqrt{2\pi\sigma}} \int_{t_1}^{t_2} e^{-u^2/(2\sigma)}\, du.
$$

## Depends on

- [Gaussian solution of the hierarchical equation and the spectrum of its linearization](hierarchical-gaussian-fixed-point-and-its-spectrum.md): the Gaussian fixed point $\exp(-a_0(\beta) z^2)$ and the Hermite eigenfunctions behind $G_4$

## Proof depends on

- [Gaussian solution of the hierarchical equation and the spectrum of its linearization](hierarchical-gaussian-fixed-point-and-its-spectrum.md): the spectrum of the linearized transformation, whose eigenvalues other than $2$ and $2/c$ are below one when $c > \sqrt 2$

## Expansion

Break into, following §4 of the source: a sequence of embedded segments $\boldsymbol\beta_n = [\beta^-_n, \beta^+_n]$ and differentiable functions $b_n(\beta)$ for which $f_n(z; \beta)$ keeps the form of a2) with estimates on $L_n$, $b_n$ and $q_n$ (the source's properties 1), 2), 3) and 1), 2′), 3)); Lemmas 1–3, which propagate these estimates from level $n$ to level $n + 1$; and $\beta_{cr} = \bigcap_n \boldsymbol\beta_n$, at which $f_n(z; \beta_{cr})$ converges to a Gaussian.

## Remarks

The source's claims beyond the statement above:

- The source states Conditions 1–2 and Theorem 1 for general $r$, with Condition 1 $c > \sqrt r$, with $r$ in place of $2$ in (4) and in $r + 1 < d_1^2$, and with $a_0 = (g + h)\beta/(r - c)$ and $\zeta = (h\beta - a_0 r)/(r - 1)$, while a1) and a2) are printed with the factors $(\frac c2 \rho)^{n_0}$ and $(\frac 2c)^{n_0}$. It proves Theorem 1 for $r = 2$: "We shall consider only the case $r = 2$ … The generalization to other cases is straight-forward" (§4). This page states the case $r = 2$.
- "The proof of Theorem 1 below shows that the Condition 2 is stable in the sense that it is fulfilled for $n > n_0$ if it is fulfilled for $n = n_0$" (Remark after Condition 2).
- For $\beta = \beta_{cr}$, Corollary 1 bounds the binary correlation function: $C_1 c^{-d(x,y)} \le \langle s_x, s_y\rangle_{n, \beta_{cr}} \le C_2 c^{-d(x,y)}$, where $d(x, y)$ is the least $k$ with $x, y$ in one block $V_{k,i}$. Theorem 2 of the source gives, for $\beta < \beta_{cr}$ in the interval, a Gaussian limit law of $s_{n,0}\, 2^{n/2}$ with variance $\sigma_1(\beta) \sim \mathrm{const}\,(\beta_{cr} - \beta)^{-1}$; Theorem 3 gives, for $\beta > \beta_{cr}$, a spontaneous magnetization $m(\beta) \sim \mathrm{const}\,(\beta - \beta_{cr})^{1/2}$, around $\pm m_n(\beta)$ of which $s_{n,0}$ has, after scaling by $2^{n/2}$, two Gaussian halves of variance $\sigma_2(\beta) \sim \mathrm{const}\,(\beta - \beta_{cr})$. The source says that "the cases $T < T_{cr}$, $T > T_{cr}$ were considered by the first author" and does not prove them in this paper.

## Sources

- P. M. Bleher and Ya. G. Sinai, "Investigation of the critical point in models of the type of Dyson's hierarchical models", *Communications in Mathematical Physics* 33 (1973), 23–42, [doi:10.1007/BF01645604](https://doi.org/10.1007/BF01645604): §1 (asymptotically hierarchical models, p. 24), §2 (the recurrence (1), the Gaussian fixed point, Conditions 1 and 2 with (4), and Theorem 1, pp. 25–28) and §4 (proof of Theorem 1).
