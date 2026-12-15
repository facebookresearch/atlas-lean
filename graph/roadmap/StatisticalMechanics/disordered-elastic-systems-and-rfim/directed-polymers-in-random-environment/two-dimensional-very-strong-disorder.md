# Very strong disorder for the 1+2 directed polymer at every temperature

In dimension $1 + 2$ the gap between the annealed and the quenched free energy is strictly positive at every $\beta > 0$, and it vanishes faster than any power of $\beta$: the critical inverse temperature for the free energy is $0$, which is therefore a point of non-analyticity.

Let $d = 2$, with the environment and the notation of [the one-dimensional page](one-dimensional-free-energy-fourth-power.md), and write $\Delta(\beta) := \lambda(\beta) - p(\beta) \ge 0$.

**Theorem.** There are constants $c > 0$ and $\beta_0 > 0$ such that for every $\beta \le \beta_0$,

$$
\exp\Bigl(-\frac{c}{\beta^4}\Bigr) \ \le\ \Delta(\beta) \ \le\ \exp\Bigl(-\frac{1}{c\,\beta^2}\Bigr).
$$

Consequently $\bar\beta_c(2) = 0$: very strong disorder holds at every $\beta > 0$, since the gap is non-decreasing in $\beta$, and $0$ is a point of non-analyticity of the free energy. Because a positive gap forces the normalized partition function to vanish, $\beta_c(2) = 0$ as well, so strong disorder also holds at every $\beta > 0$.

The two bounds do not match, and the source expects the lower one, from the second moment method, to give the right order of $\log \Delta(\beta)$.

The upper bound on $\Delta$ runs the coarse-grained fractional moment argument at the much larger scale $n \asymp \exp(C/\beta^4)$, with a change of measure that alters the covariance of the Gaussian environment, introducing negative correlations around each corridor, rather than shifting its mean.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): the partition function and its normalization
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): the quenched free energy and the annealed bound

## Proof depends on

- [Fractional moment with change of measure and a finite-volume criterion](fractional-moment-change-of-measure-criterion.md): the fractional moment method with a tilted environment
- [Free energy of the 1+1 directed polymer at high temperature](one-dimensional-free-energy-fourth-power.md): the coarse-graining over corridors that this argument carries to the plane

## Sources

- H. Lacoin, "New bounds for the free energy of directed polymers in dimension $1 + 1$ and $1 + 2$", *Communications in Mathematical Physics* 294 (2010), 471–503, [doi:10.1007/s00220-009-0957-3](https://doi.org/10.1007/s00220-009-0957-3): Theorem 1.6, proved in §4 (upper bound) and §7 (lower bound), as read in the author's preprint [arXiv:0901.0699](https://arxiv.org/abs/0901.0699), whose numbering is used here; the published edition was not read. The source writes $p(\beta)$ for $-\Delta(\beta)$.
