# Tail risk and kurtosis

Let $\sigma > 0$ and $p \in (0, 1]$. Let $L$ be the Laplace
(symmetric exponential) law with location $0$ and scale $\sigma/\sqrt2$, that is, with density
$x \mapsto e^{-\sqrt2\,|x|/\sigma}/(\sqrt2\,\sigma)$, and let $U$ be the uniform law on
$[-\sqrt3\,\sigma, \sqrt3\,\sigma]$. Let $y$ be a real random variable whose law is the mixture
$pL + (1 - p)U$: with probability $p$ it follows $L$, and with probability $1 - p$ it follows $U$.
For a random variable or law $z$, write $\kappa_z = E[z^4]/E[z^2]^2 - 3$ for its excess kurtosis,
and let $\Phi$ be the distribution function of the standard normal law. Then:

1. $L$ and $U$ both have mean $0$ and second moment $\sigma^2$;
2. $\kappa_U = -6/5$, $\kappa_L = 3$ and $\kappa_y = (1 - p)\kappa_U + p\,\kappa_L$, and
   $\kappa_y < 0$ exactly when $p < 2/7$;
3. $y$ is square integrable, with mean $0$ and standard deviation $\sigma$, and
   $\Pr(y < -\tau\sigma) > 0$ for every $\tau > 0$;
4. $y$ exhibits tail risks: $\log\Pr(y < -\tau\sigma)/\log\Phi(-\tau) \to 0$ as $\tau \to \infty$.

## Sources

- Example 1 of D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, *Microeconomic origins of macroeconomic tail risks*, American Economic Review 107(1) (2017), 54–108, Section II.A, equation (5) and footnote 13 (the version read: the published version, deposited on the MIT Department of Economics website), which is stated there for every $p > 0$ and aggregate output with this mixture law of the symmetric exponential and uniform laws with mean $0$ and variance $\sigma^2$; the threshold $2/7$ is derived here.
