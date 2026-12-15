# Free energy of the 1+1 directed polymer at high temperature

In dimension $1 + 1$ the gap between the annealed and the quenched free energy is of order $\beta^4$ as $\beta \downarrow 0$, with a logarithmic correction in the upper bound for a general environment and none for a Gaussian one.

Let $d = 1$ and let $(\omega(i, x))$ be i.i.d., centred, of unit variance, with $\lambda(\beta) = \log \mathbb{E}[e^{\beta \omega(1,0)}] < \infty$ for every $\beta$ in a neighbourhood of $0$. Write $\Delta(\beta) := \lambda(\beta) - p(\beta) \ge 0$ for the gap at the quenched free energy $p(\beta)$.

**Theorem (general environment).** There are constants $c > 0$ and $\beta_0 > 0$, depending on the law of the environment, such that for every $0 \le \beta \le \beta_0$,

$$
c\, \beta^4 \ \le\ \Delta(\beta) \ \le\ \frac{1}{c}\, \beta^4 \bigl[1 + (\log \beta)^2\bigr].
$$

**Theorem (Gaussian environment).** If the environment is standard Gaussian there is a constant $c > 0$ such that for every $\beta \le 1$,

$$
c\, \beta^4 \ \le\ \Delta(\beta) \ \le\ \frac{1}{c}\, \beta^4 ,
$$

so $\Delta(\beta) \asymp \beta^4$ as $\beta \downarrow 0$.

Since the gap is non-decreasing in $\beta$, a strictly positive value at small $\beta$ gives one at every $\beta > 0$, so the critical inverse temperature for the free energy vanishes: $\bar\beta_c(1) = 0$. The source records that this was first proved by Comets and Vargas, and sharpens it to the rate above.

The source attributes the logarithmic factor in the first bound to the method rather than to the model, and removes it in the Gaussian case by replica coupling.

The lower bound on $\Delta$ is the fractional moment criterion, sharpened by replacing the single-scale check with a coarse-graining over corridors: the walk's trajectory is classified by the sequence of intervals of width $\sqrt{n}$ that it occupies at the times $n, 2n, \dots$, and the partition function is split along that classification. The scale is $n \asymp \beta^{-4}$ and the exponent may be fixed at $\theta = 1/2$, which is what removes the logarithmic factor.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): the partition function and its normalization
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): the quenched free energy and the annealed bound

## Proof depends on

- [Fractional moment with change of measure and a finite-volume criterion](fractional-moment-change-of-measure-criterion.md): the fractional moment method with a tilted environment
- [Comets–Shiga–Yoshida replica-overlap localization theorem](comets-shiga-yoshida-localization-characterization.md): the link between the free-energy gap and the replica overlap

## Sources

- H. Lacoin, "New bounds for the free energy of directed polymers in dimension $1 + 1$ and $1 + 2$", *Communications in Mathematical Physics* 294 (2010), 471–503, [doi:10.1007/s00220-009-0957-3](https://doi.org/10.1007/s00220-009-0957-3): Theorems 1.4 and 1.5, proved in §3 (upper bounds on the free energy) and §§5–6 (lower bounds), as read in the author's preprint [arXiv:0901.0699](https://arxiv.org/abs/0901.0699), whose numbering is used here; the published edition was not read. The source writes $p(\beta)$ for $-\Delta(\beta)$.
