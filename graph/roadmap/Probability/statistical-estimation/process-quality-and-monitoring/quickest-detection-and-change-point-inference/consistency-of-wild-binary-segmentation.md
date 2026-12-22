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

The remaining step is to localize the winning split when $N\ge1$. For jump sizes $\Delta_i=|f_{\eta_i+1}-f_{\eta_i}|$, seek radii $r_i=K\log T/\Delta_i^2$ with a common constant $K>0$. Rule out the local obstruction below on the isolation and noise events, or bound the probability of their intersection with that obstruction by a constant times $T^{-1}$. Account for winning intervals that span multiple jumps, using the standardized interval sums as well as the CUSUM errors as in Appendix A. Check that the signal and threshold constants give $\delta_T\ge2$, $r_i<\delta_T/3$ and the two threshold inequalities of the recursion criterion with $\lambda=\sqrt{8\log T}$.

## Depends on

None.

## Proof depends on

- [Gaussian concentration for linear functions](../../../concentration-inequalities/gaussian-concentration-for-linear-functions/gaussian-linear-tail.md)
- [CUSUM and the two-block least-squares fit](wild-binary-segmentation/cusum-projection.md)
- [CUSUM loss away from a single change point](wild-binary-segmentation/single-jump-cusum.md)
- [Uniform Gaussian bounds for CUSUMs and interval sums](wild-binary-segmentation/uniform-gaussian-noise.md)
- [Isolation of change points by random intervals](wild-binary-segmentation/middle-third-isolation.md)
- [A local obstruction to recovery by wild binary segmentation](wild-binary-segmentation/recursion-obstruction.md)

## Sources

- P. Fryzlewicz, "Wild binary segmentation for multiple change-point detection", *The Annals of Statistics*, 2014, Section 3.3 and Theorem 3.2, <https://doi.org/10.1214/14-aos1245>.
- P. Fryzlewicz, *Wild binary segmentation for multiple change-point detection*, Appendix A, (10), Lemma A.1 and proof of Theorem 3.2, especially (17)–(24), reprint pp. 25–26 and 31–34, for the noise events, isolation and localization argument. The [arXiv:1411.0858v1 listing](https://arxiv.org/abs/1411.0858v1) records publication in *The Annals of Statistics* 42 (2014), 2243–2281 (listing read 2026-12-22).
