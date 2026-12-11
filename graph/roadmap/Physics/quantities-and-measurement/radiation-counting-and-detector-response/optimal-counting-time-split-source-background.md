# Optimal division of counting time between source and background

With a fixed total counting time, the variance of a background-subtracted count rate is smallest when the source-plus-background and background-only counting times stand in the ratio of the square roots of their rates.

Let $R_g > 0$ be the gross count rate (source plus background) and $R_b > 0$ the background count rate. Counting for times $t_g > 0$ and $t_b > 0$ gives independent Poisson counts $N_g$ and $N_b$ with means $R_g t_g$ and $R_b t_b$, and the net-rate estimate $\hat r = N_g / t_g - N_b / t_b$, an unbiased estimate of $R_g - R_b$ with variance

$$
\sigma^2(t_g, t_b) = \frac{R_g}{t_g} + \frac{R_b}{t_b}.
$$

**Theorem.** Fix a total time $T > 0$. Over all $t_g, t_b > 0$ with $t_g + t_b = T$, the variance $\sigma^2(t_g, t_b)$ has a unique minimizer, given by

$$
\frac{t_g}{t_b} = \sqrt{\frac{R_g}{R_b}}, \qquad t_g = \frac{\sqrt{R_g}}{\sqrt{R_g} + \sqrt{R_b}}\, T,
$$

and the minimum value is $\big(\sqrt{R_g} + \sqrt{R_b}\big)^2 / T$. Equal division $t_g = t_b = T/2$ is optimal exactly when $R_g = R_b$.

Both rates must be positive: for $R_b = 0$ the infimum $R_g / T$ is approached as $t_b \to 0$ and is not attained on the open constraint set. Rates are counts per unit time, so the ratio $t_g / t_b$ is dimensionless and independent of the time unit. The model assumes steady rates and no dead-time losses during either counting period.

## Depends on

None.

## Proof depends on

None.

## Expansion

Substitute $t_b = T - t_g$ and minimize $\phi(t) = R_g / t + R_b / (T - t)$ on $(0, T)$. The function is strictly convex there, since $\phi''(t) = 2R_g / t^3 + 2R_b / (T - t)^3 > 0$, and tends to $+\infty$ at both ends, so it has a unique minimizer, the zero of $\phi'(t) = -R_g / t^2 + R_b / (T - t)^2$, which is $t / (T - t) = \sqrt{R_g / R_b}$. Substituting gives the minimum value. The variance formula itself is the variance of a Poisson count, equal to its mean, together with independence of the two counts.

## Sources

- B. R. Pauw and S. Tardif, *The optimal division between sample and background measurement time for photon counting experiments*, arXiv preprint (2012), [arXiv:1210.5329v1](https://arxiv.org/abs/1210.5329v1), Eqs. (1), (2) and (6).
- MIT Department of Physics, *Poisson Statistics* (Experimental Physics I & II "Junior Lab" lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17expii/), Section I: counting statistics of independent random events.
