# Schwinger–Dyson (loop) equations for one-dimensional beta-ensembles

Integrating by parts against the Gibbs density of a one-dimensional $\beta$-ensemble with smooth potential $V$ yields exact Schwinger–Dyson (loop) identities relating the empirical Stieltjes transform $m_N(z)$, its variance, and $V'$.

Let $\mathbb{P}_{N,\beta,V}$ be a one-dimensional $\beta$-ensemble ($N \ge 1$, $\beta > 0$) with a $C^2$ admissible confining potential $V : \mathbb{R} \to \mathbb{R}$ whose derivative satisfies $|V'(x)| \le C e^{c |x|}$ (or polynomial growth) so that boundary terms vanish at $\pm \infty$. Let $m_N(z) := \frac{1}{N} \sum_{i=1}^N \frac{1}{\lambda_i - z}$ be the empirical Stieltjes transform for $z \in \mathbb{C} \setminus \mathbb{R}$.

1. **General integration-by-parts identity:** For any bounded $C^1$ test function $h : \mathbb{R} \to \mathbb{C}$ with bounded derivative $h'$ such that $V' h$ is integrable against the one-particle marginal (in particular, $h(x) = (x - z)^{-1}$ for $z \in \mathbb{C} \setminus \mathbb{R}$),

    $$
    \mathbb{E}\!\left[\frac{\beta}{2} \sum_{1 \le i \ne j \le N} \frac{h(\lambda_i) - h(\lambda_j)}{\lambda_i - \lambda_j} + \sum_{i=1}^N h'(\lambda_i) - \frac{\beta N}{2} \sum_{i=1}^N V'(\lambda_i) h(\lambda_i)\right] = 0.
    $$

2. **First loop equation (resolvent form):** Specializing to $h(x) = (x - z)^{-1}$ for $z \in \mathbb{C} \setminus \mathbb{R}$ and using $\frac{(x - z)^{-1} - (y - z)^{-1}}{x - y} = -\frac{1}{(x - z)(y - z)}$ yields the exact identity

    $$
    \mathbb{E}\bigl[m_N(z)^2\bigr] + \frac{1}{N}\!\left(\frac{2}{\beta} - 1\right) \mathbb{E}\bigl[m_N'(z)\bigr] + \mathbb{E}\!\left[\frac{1}{N}\sum_{i=1}^N \frac{V'(\lambda_i)}{\lambda_i - z}\right] = 0.
    $$

    Rewriting $\mathbb{E}[m_N(z)^2] = (\mathbb{E}[m_N(z)])^2 + \operatorname{Var}(m_N(z))$ and inserting $V'(\lambda_i) = V'(z) + (V'(\lambda_i) - V'(z))$ exposes both the macroscopic spectral curve $m_V(z)^2 + V'(z) m_V(z) + P_V(z) = 0$ and the $O(N^{-1})$ mean shift proportional to $(2/\beta - 1)$.

## Depends on

- [Stieltjes transform of a probability measure](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)

## Proof depends on

- [Stieltjes transform of a probability measure](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)

## Sources

- K. Johansson, *On fluctuations of eigenvalues of random Hermitian matrices*, Duke Math. J. 91 (1998), no. 1, 151–204, [DOI](https://doi.org/10.1215/S0012-7094-98-09108-6), Section 3, Lemma 3.1.
- G. Borot and A. Guionnet, *Asymptotic expansion of $\beta$ matrix models in the one-cut regime*, Comm. Math. Phys. 317 (2013), no. 2, 447–483, [DOI](https://doi.org/10.1007/s00220-012-1619-4), Section 2.2, Lemma 2.1.
