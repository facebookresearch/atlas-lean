# Schwartz's posterior consistency theorem

If the prior charges every Kullback-Leibler neighbourhood of the true density and exponentially powerful tests exist against the complement of a set, the posterior mass of that complement vanishes almost surely.

**Theorem (Schwartz).** Let $\mathcal{P}$ be a set of probability densities with respect to a $\sigma$-finite measure $\mu$ on $\mathcal{X}$, let $\Pi$ be a prior on $\mathcal{P}$, and let $X_1,X_2,\dots$ be i.i.d. with density $p_0$. Assume

$$
\Pi\Bigl(p:\int p_0\log\frac{p_0}{p}\,d\mu<\varepsilon\Bigr)>0\qquad\text{for every }\varepsilon>0 .
$$

Let $\mathcal{U}\subseteq\mathcal{P}$ be measurable and suppose there are tests $\phi_n=\phi_n(X_1,\dots,X_n)\in[0,1]$ and constants $C,c>0$ with

$$
P_0^n\phi_n\to0,\qquad \sup_{p\in\mathcal{P}\setminus\mathcal{U}}P^n(1-\phi_n)\le Ce^{-cn}.
$$

Then $\Pi(\mathcal{P}\setminus\mathcal{U}\mid X_1,\dots,X_n)\to0$ almost surely under $P_0^\infty$. In particular, if such tests exist for every weak neighbourhood $\mathcal{U}$ of $p_0$, the posterior is weakly consistent at $p_0$.

Uniformly consistent tests for weak neighbourhoods always exist, so Kullback–Leibler support alone gives weak consistency. For strong (Hellinger or $L^1$) neighbourhoods, entropy or sieve conditions are the standard sufficient route to the required tests.

## Expansion

Write the posterior mass of $\mathcal{P}\setminus\mathcal{U}$ as a ratio of integrated likelihood ratios $\prod_ip(X_i)/p_0(X_i)$. Lower-bound the denominator: by the Kullback–Leibler support condition, Fatou's lemma and the strong law, it eventually exceeds $e^{-n\beta}$ almost surely for every $\beta>0$. If only consistent tests are given, upgrade them in the i.i.d. setting: fix a test on blocks of $m$ observations with both errors below $1/4$ and take the majority vote over the $\lfloor n/m\rfloor$ independent blocks, which by Hoeffding's inequality has both errors at most $e^{-cn}$ for all sufficiently large $n$. Then $E\,\phi_n\le e^{-cn}$ is summable, so $\phi_n\to0$ almost surely by Borel–Cantelli, and the numerator on $\{\phi_n=0\}$ has expectation at most $e^{-cn}$; combine with the denominator bound and Borel–Cantelli again.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Schwartz, *On Bayes procedures*, Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 4 (1965), 10–26, Theorem 6.1, <https://doi.org/10.1007/BF00535479>.
- S. Ghosal and A. van der Vaart, *Fundamentals of Nonparametric Bayesian Inference*, Cambridge University Press (2017), Chapter 6, Section 6.4, <https://doi.org/10.1017/9781139029834>.
