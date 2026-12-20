# Maximum-likelihood mean life from decays observed in a finite window

For exponential decay times recorded only inside a window of length $T$, the maximum-likelihood decay rate exists and is unique exactly when the mean of the shifted decay times lies strictly between $0$ and $T/2$; the estimated mean life then exceeds that mean.

Let $0 \le a < b$ and $T = b - a$. Decay times are independent, exponentially distributed with unknown rate $\lambda > 0$ (mean life $1/\lambda$), and a decay is recorded only if its time falls in $[a, b]$, as when a start delay and a finite timing ramp bound the measurement. The recorded times $t_1, \dots, t_N$ ($N \ge 1$) are then independent with density $\lambda e^{-\lambda t} / (e^{-\lambda a} - e^{-\lambda b})$ on $[a, b]$. Write $s_i = t_i - a$ and $\bar s = \frac1N \sum_i s_i \in [0, T]$, and define for $\lambda > 0$

$$
g(\lambda) = \frac{1}{\lambda} - \frac{T}{e^{\lambda T} - 1}.
$$

**Theorem.**

1. The log-likelihood of $\lambda$ is $\ell(\lambda) = N\log\lambda - \lambda\sum_i s_i - N\log(1 - e^{-\lambda T})$ up to a term independent of $\lambda$; it is strictly concave on $(0, \infty)$ with $\ell'(\lambda) = N(g(\lambda) - \bar s)$.
2. $g$ is strictly decreasing on $(0, \infty)$, with $g(\lambda) \to T/2$ as $\lambda \to 0^+$ and $g(\lambda) \to 0$ as $\lambda \to \infty$.
3. A maximum-likelihood estimate $\hat\lambda \in (0, \infty)$ exists if and only if $0 < \bar s < T/2$; it is then unique and is the solution of $g(\hat\lambda) = \bar s$.
4. In that case the estimated mean life satisfies $1/\hat\lambda > \bar s$: the sample mean of the shifted times underestimates the mean life.

If $\bar s \ge T/2$, $\ell$ increases toward $\lambda \to 0^+$; if $\bar s = 0$ it increases without bound in $\lambda$; neither has a maximizer. The start offset $a$ drops out (memorylessness), so only the window length $T$ matters.

## Depends on

- [Maximum likelihood estimator](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/is-maximum-likelihood-estimator.md)

## Proof depends on

- [The memoryless property characterizes the exponential law](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md)

## Expansion

Conditioned on $[a, b]$, the density is $\lambda e^{-\lambda s}/(1 - e^{-\lambda T})$ in $s = t - a \in [0, T]$, which removes $a$. Differentiating gives $\ell'(\lambda) = N(g(\lambda) - \bar s)$ and $\ell''(\lambda) = N g'(\lambda)$, where $-g'(\lambda) = 1/\lambda^2 - T^2 e^{\lambda T}/(e^{\lambda T} - 1)^2$ is the variance of the window-conditioned law. With $x = \lambda T > 0$, its positivity is $2\sinh(x/2) > x$. The limits of $g$ come from $T/(e^{x} - 1) = 1/\lambda - T/2 + O(\lambda)$ as $\lambda \to 0$. Parts 3 and 4 follow from strict concavity, the range $(0, T/2)$ of $g$, and $g(\lambda) < 1/\lambda$.

## Sources

- W. L. Deemer and D. F. Votaw, *Estimation of parameters of truncated or censored exponential distributions*, Annals of Mathematical Statistics 26(3), 498–504 (1955), [doi:10.1214/aoms/1177728494](https://doi.org/10.1214/aoms/1177728494): maximum-likelihood estimation for the truncated exponential law.
- MIT Department of Physics, *The Speed and Decay of Cosmic-Ray Muons* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp14/): measurement of the mean life with a delayed start and a finite time-to-amplitude ramp.
