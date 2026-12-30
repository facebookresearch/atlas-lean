# Chebyshev bound on the defect probability

Let $X$ be a square-integrable real random variable on a probability space $(\Omega,\mathcal{F},P)$.
Write $\mu$ for its mean and suppose its standard deviation $\sigma$ is positive.
For real specification limits $L$ and $U$, suppose that

$$C_{pk} = \min\left\{\frac{U-\mu}{3\sigma}, \frac{\mu-L}{3\sigma}\right\} > 0.$$

Then $L < \mu < U$. Every observation outside the closed interval $[L,U]$ satisfies
$\lvert X-\mu\rvert > 3\sigma C_{pk}$, and the defect probability satisfies

$$P(X < L \text{ or } X > U) \le \frac{1}{9 C_{pk}^2}.$$

## Sources

- NIST/SEMATECH *e-Handbook of Statistical Methods*, Section 6.1.6, process capability indices $C_p$ and $C_{pk}$ and $C_{pk} = C_p(1 - k)$.
