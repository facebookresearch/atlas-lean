# Very strong disorder for the 1+2 directed polymer at every $\beta > 0$ with $\lambda(\beta) < \infty$

In dimension $1 + 2$ the gap between the annealed and the quenched free energy is strictly positive at every $\beta > 0$ with $\lambda(\beta) < \infty$, where $\lambda$ is the logarithm of the moment generating function of the environment, and it vanishes faster than any power of $\beta$ as $\beta \downarrow 0$: the critical inverse temperature for the free energy is $0$, which is therefore a point of non-analyticity of the gap.

Let $d = 2$ and let $(\omega(i, x))$ be i.i.d., centred, of unit variance, with $\lambda(\beta') = \log \mathbb{E}[e^{\beta' \omega(1,0)}] < \infty$ for every $0 \le \beta' \le B$, some $B > 0$. Write $\Delta(\beta) := \lambda(\beta) - p(\beta) \ge 0$ for the gap at the quenched free energy $p(\beta)$.

**Theorem.** There are constants $c > 0$ and $\beta_0 > 0$ such that for every $0 < \beta \le \beta_0$,

$$
\exp\Bigl(-\frac{c}{\beta^4}\Bigr) \ \le\ \Delta(\beta) \ \le\ \exp\Bigl(-\frac{1}{c\,\beta^2}\Bigr).
$$

Consequently the critical inverse temperature for very strong disorder vanishes, $\bar\beta_c(2) = 0$: the gap is non-decreasing in $\beta$, so very strong disorder holds at every $\beta > 0$ at which $\lambda(\beta)$ is finite, and $0$ is a point of non-analyticity of the gap $\Delta$: by the two bounds, $\Delta(\beta)$ is positive for small $\beta > 0$ and smaller than every power of $\beta$. Because a positive gap forces the normalized partition function to vanish, the critical inverse temperature for strong disorder vanishes too, $\beta_c(2) = 0$, so strong disorder also holds there.

The two bounds do not match: their exponents differ by a factor $\beta^{-2}$.

The lower bound on $\Delta$ runs the fractional moment estimate with a coarse-graining over corridors at the much larger scale $n \asymp \exp(C/\beta^4)$, and with a change of measure that, for a Gaussian environment, alters its covariance by introducing negative correlations around each corridor rather than shifting its mean; for a general environment the same effect is obtained by penalizing environments with too much correlation in a block.

## Remarks

The source's claims beyond the statement above. Its free energy $p(\beta)$ is $-\Delta(\beta) < 0$. In Remark 1.8, p. 4, it expects its lower bound on this $p(\beta)$, which comes from a second-moment argument, to give the correct order of magnitude of $\log(-p(\beta)) = \log \Delta(\beta)$, so the bound it expects to be sharp is the upper bound on $\Delta$ above.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): the partition function and its normalization
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): the quenched free energy, its monotonicity in $\beta$, and that a positive gap forces $W_N \to 0$

## Proof depends on

- [Fractional moment bound on the free-energy gap](fractional-moment-bound-on-the-free-energy-gap.md): the fractional moment bound on $\Delta(\beta)$

## Sources

- H. Lacoin, "New bounds for the free energy of directed polymers in dimension $1 + 1$ and $1 + 2$", *Communications in Mathematical Physics* 294 (2010), 471–503, [doi:10.1007/s00220-009-0957-3](https://doi.org/10.1007/s00220-009-0957-3): Theorem 1.6, whose lower bound on $\Delta$ is proved in §4 and whose upper bound on $\Delta$ is proved in §7, with Proposition 1.3, p. 3, for the almost-sure limit and its monotonicity in $\beta$ under (1.4); numbering as read in [arXiv:0901.0699v3](https://arxiv.org/abs/0901.0699v3), the author's final version accepted for publication; the published edition was not read. The source writes $p(\beta)$ for $-\Delta(\beta)$, so its section titles name the opposite bound.
