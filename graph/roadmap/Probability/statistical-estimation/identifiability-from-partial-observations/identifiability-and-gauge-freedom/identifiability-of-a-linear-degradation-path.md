# Identifiability of a linear degradation path

Let $Y_j = \theta_0 + \theta_1 t_j + \varepsilon_j$ for $j = 1, 2$, with known design times $t_1, t_2 \in \mathbb{R}$ and
parameter $\theta = (\theta_0, \theta_1) \in \mathbb{R}^2$. The noise $(\varepsilon_1, \varepsilon_2)$ has a known joint law
that does not depend on $\theta$. Each coordinate has mean zero and finite second moment. The errors need not be independent;
independent normal errors with mean zero and variance $\sigma^2 > 0$ are one example.

The map from $\theta$ to the [joint law of the readings](linear-degradation-law.md) $(Y_1, Y_2)$ is injective if and only if
$t_1 \ne t_2$.

- At distinct times, for every $\theta$, the means $m_j = \mathbb{E}[Y_j]$ determine the slope and intercept by

    $$
    \theta_1 = \frac{m_2 - m_1}{t_2 - t_1}, \qquad
    \theta_0 = m_1 - t_1 \frac{m_2 - m_1}{t_2 - t_1}.
    $$

- At a repeated time $t_1 = t_2 = t$, the parameters $(0, 0)$ and $(-t, 1)$ give the same joint law.

An unknown bias in the noise mean, nonlinear degradation and prognosis are outside this result.

## Sources

- NIST/SEMATECH *e-Handbook of Statistical Methods*, Section 8.4.2.3, degradation models with a parameter drifting linearly in time, <https://www.itl.nist.gov/div898/handbook/apr/section4/apr423.htm>.
