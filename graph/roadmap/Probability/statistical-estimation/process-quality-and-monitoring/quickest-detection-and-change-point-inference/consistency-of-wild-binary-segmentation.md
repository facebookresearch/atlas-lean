# Consistency of wild binary segmentation

Wild binary segmentation, which computes CUSUM statistics on many randomly drawn sub-intervals before splitting, estimates the number and locations of multiple change points consistently under a minimal joint condition on their spacing and jump sizes.

**Theorem (Fryzlewicz).** Let $X_t = f_t + \varepsilon_t$, $t = 1, \dots, T$, with $\varepsilon_t$ i.i.d. $N(0, 1)$ and $f$ piecewise constant with $N \ge 0$ change points $\eta_1 < \dots < \eta_N$ (with $\eta_0 = 0$, $\eta_{N+1} = T$, so $f$ is constant on each $\{\eta_i + 1, \dots, \eta_{i+1}\}$), and $|f_t| \le \bar f$ for a constant $\bar f$. When $N \ge 1$ let $\delta_T = \min_{0 \le i \le N}(\eta_{i+1} - \eta_i)$ and $f_T = \min_{1 \le i \le N}|f_{\eta_i + 1} - f_{\eta_i}|$, the minimum over actual jumps.

*Estimator.* For integers $s \le b < e$ let $n = e - s + 1$ and

$$
\tilde X^b_{s,e} = \sqrt{\frac{e - b}{n(b - s + 1)}}\sum_{t=s}^{b} X_t - \sqrt{\frac{b - s + 1}{n(e - b)}}\sum_{t=b+1}^{e} X_t .
$$

Draw intervals $[s_m, e_m]$, $m = 1, \dots, M$, independently of the data and of each other, uniformly from $\{(s, e) : 1 \le s < e \le T\}$. Given a threshold $\zeta_T$, the procedure applied to a segment $[s, e]$ (inclusive) stops if $e - s < 1$ or if $\mathcal{M}_{s,e} = \{m : [s_m, e_m] \subseteq [s, e]\}$ is empty; otherwise it selects $(m_0, b_0)$ maximizing $|\tilde X^b_{s_m, e_m}|$ over $m \in \mathcal{M}_{s,e}$ and $s_m \le b < e_m$, stops if this maximum is at most $\zeta_T$, and otherwise records $b_0$ as an estimated change point and recurses on $[s, b_0]$ and $[b_0 + 1, e]$. It is started on $[1, T]$, yielding $\hat N$ and $\hat\eta_1 < \dots < \hat\eta_{\hat N}$.

*Consistency.* There are constants $\underline C$, $C_1$, $C_2$, $C_3$, $C_4 > 0$, not depending on $T$ (they may depend on $\bar f$), such that if $N \ge 1$, $\delta_T^{1/2}f_T \ge \underline{C}\log^{1/2}T$, and

$$
C_1\log^{1/2}T \le \zeta_T \le C_2\,\delta_T^{1/2}f_T ,
$$

then

$$
\mathbb{P}\Bigl( \hat N = N,\ \max_{1 \le i \le N}|\hat\eta_i - \eta_i| \le C_3\log T\, f_T^{-2} \Bigr) \ \ge\ 1 - C_4T^{-1} - T\delta_T^{-1}\Bigl(1 - \frac{\delta_T^2}{9T^2}\Bigr)^M .
$$

Here $C_1$ is required to be sufficiently large and $C_2$ sufficiently small (they are fixed by the theorem, not free); for example the threshold $\zeta_T = \sqrt{T/2}$ in a single-jump problem with $\delta_T = T/2$, $f_T = 1$ is not allowed. If $N = 0$, then $\mathbb{P}(\hat N = 0) \ge 1 - C_4T^{-1}$ for every $\zeta_T \ge C_1\log^{1/2}T$. The displayed bound is a finite-$M$ statement; it yields consistency ($\hat N = N$ and localization with probability tending to one) when $M \ge 9T^2\delta_T^{-2}\log(T^2\delta_T^{-1})$, since then the interval-miss term is at most $T^{-1}$.

## Expansion

The node needs: the population CUSUM contrast of a piecewise-constant signal on an interval containing exactly one change point, which is maximized at that change point and is bounded below by a constant times $\min(\text{distances to the interval ends})^{1/2}$ times the jump; the noise contrasts $\tilde\varepsilon^b_{s,e}$, which are standard Gaussian since the CUSUM weights form a unit vector, and the union bound over the at most $T^3$ triples $(s, b, e)$ giving $\max|\tilde\varepsilon^b_{s,e}| \le \sqrt{8\log T}$ with probability at least $1 - 2T^3e^{-4\log T} = 1 - 2T^{-1}$ (so the lower threshold constant is chosen with $C_1 > \sqrt 8$); an isolation lemma: for each change point, at least one of the $M$ random intervals contains it and no other change point, with both ends at distance at least $\delta_T/3$, except with probability at most $T\delta_T^{-1}(1 - \delta_T^2/(9T^2))^M$; and an induction over the recursion showing that on these events every detection lies within $C_3\log T/f_T^2$ of an undetected true change point (using $\zeta_T \le C_2\delta_T^{1/2}f_T$ for detection and $\zeta_T \ge C_1\log^{1/2}T$ to exclude spurious splits on segments without change points). The $N = 0$ statement is the last step alone.

## Depends on

None.

## Proof depends on

- [Gaussian concentration for linear functions](../../../concentration-inequalities/gaussian-concentration-for-linear-functions/gaussian-linear-tail.md)

## Sources

- P. Fryzlewicz, "Wild binary segmentation for multiple change-point detection", *The Annals of Statistics*, 2014, Section 3.3 and Theorem 3.2, <https://doi.org/10.1214/14-aos1245>.
