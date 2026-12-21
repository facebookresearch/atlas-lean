# Pollak's asymptotic optimality of the Shiryaev–Roberts procedure

Among detection rules with a given average run length to false alarm, a Shiryaev–Roberts procedure started from its quasi-stationary law minimizes the worst conditional average detection delay up to a vanishing term, and that delay is about $\log\gamma / I$.

**Theorem (Pollak).** Let $X_1, X_2, \dots$ be independent with density $f_0$ before an unknown change time $\nu \in \{0, 1, 2, \dots\}$ and $f_1$ from time $\nu + 1$ on, with $I = \int f_1\log(f_1/f_0) \in (0, \infty)$, $\mathbb{E}_{f_1}[(\log(f_1/f_0)(X_1))^2] < \infty$, and with the law of $\log(f_1/f_0)(X_1)$ under $f_0$ continuous (in particular nonarithmetic). For a stopping time $T$ with $\mathbb{P}_\infty(T > \nu) > 0$ for all $\nu \ge 0$, define

$$
\mathcal{D}(T) = \sup_{\nu \ge 0} \mathbb{E}_\nu[T - \nu \mid T > \nu],
$$

and let $\mathcal{C}_\gamma$ be the class of such stopping times with $\mathbb{E}_\infty T \ge \gamma$. Let $R_n^\ast = (1 + R_{n-1}^\ast) f_1(X_n)/f_0(X_n)$ be the Shiryaev–Roberts recursion started from $R_0^\ast$ drawn, independently of the data, from the quasi-stationary distribution of the Shiryaev–Roberts statistic under $f_0$ given no alarm (which exists under these assumptions), and $T_A^\ast = \inf\{n \ge 1 : R_n^\ast \ge A\}$, with $A = A_\gamma$ chosen so that $\mathbb{E}_\infty T_A^\ast = \gamma$ (possible by continuity of $A \mapsto \mathbb{E}_\infty T_A^\ast$ under the continuity assumption). Then as $\gamma \to \infty$,

$$
\mathcal{D}(T_{A_\gamma}^\ast) = \inf_{T \in \mathcal{C}_\gamma} \mathcal{D}(T) + o(1), \qquad \mathcal{D}(T_{A_\gamma}^\ast) = \frac{\log\gamma}{I} + O(1).
$$

## Expansion

The node needs: the Shiryaev–Roberts statistic as the limit of Bayesian (Shiryaev) posterior odds under geometric priors with vanishing parameter; Pollak's lower bound, comparing the conditional delays of any $T \in \mathcal{C}_\gamma$ with Bayes risks along such priors; existence of the quasi-stationary distribution of the Shiryaev–Roberts process killed at the threshold; the equalizer property of the quasi-stationary start, making $\mathbb{E}_\nu[T - \nu \mid T > \nu]$ independent of $\nu$; continuity of the run length in the threshold for exact calibration; and nonlinear renewal theory for the overshoot, giving $\log\gamma/I + O(1)$. The positivity requirement $\mathbb{P}_\infty(T > \nu) > 0$ keeps the conditional delays well defined (it excludes rules such as $T = \lceil\gamma\rceil$ for which conditioning events become null).

## Depends on

- [Shiryaev's theorem: Bayesian optimality of the Shiryaev rule](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/shiryaev-time-optimal.md)
- [Lorden's worst-case detection delay](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lorden-delay.md)

## Proof depends on

- [Shiryaev's theorem: Bayesian optimality of the Shiryaev rule](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/shiryaev-time-optimal.md)
- [Lorden's worst-case detection delay](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lorden-delay.md)
- [Moustakides' theorem: optimality of CUSUM under Lorden's criterion](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/cusum-time-lorden-delay-le.md)
- [Shewhart signal from a calibrated reading](../shewhart-signal-from-a-calibrated-reading.md)

## Sources

- M. Pollak, "Optimal detection of a change in distribution", *The Annals of Statistics*, 1985, Theorem 1, <https://doi.org/10.1214/aos/1176346587>.
