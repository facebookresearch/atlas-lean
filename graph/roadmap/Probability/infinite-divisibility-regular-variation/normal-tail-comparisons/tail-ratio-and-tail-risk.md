# Tail ratio and tail risk of a random variable

Let $z$ be a real random variable with finite, positive standard deviation $\operatorname{stdev}(z)$, and let $\Phi$ be the distribution function of the standard normal distribution. For $\tau > 0$, the *tail ratio* of $z$ is

$$r_z(\tau) = \frac{\log \Pr\bigl(z < \mathbb E[z] - \tau \cdot \operatorname{stdev}(z)\bigr)}{\log \Phi(-\tau)}.$$

The random variable $z$ *exhibits tail risks* (relative to the normal distribution) if $r_z(\tau) \to 0$ as $\tau \to \infty$.

The two logarithms refer to declines of strictly more than $\tau$ standard deviations below the respective means. If the probability in the numerator is zero, set $r_z(\tau)=+\infty$.

## Remarks

The source's claims beyond the statement above. “$r_z(\tau)<1$ if and only if the probability of a $\tau$ standard deviation decline in $z$ is greater than the corresponding probability under the normal distribution.” — Acemoglu, Ozdaglar and Tahbaz-Salehi, §II.A, p. 62, immediately after (4).

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section I (the economy, Proposition 1 and the Domar weights), Section II.A (equation (4), Definitions 1 and 2) and Section II.B (the tail ratios $R_n(\tau_n)$ and Definition 3). Section II.A also discusses light-tailed examples.
