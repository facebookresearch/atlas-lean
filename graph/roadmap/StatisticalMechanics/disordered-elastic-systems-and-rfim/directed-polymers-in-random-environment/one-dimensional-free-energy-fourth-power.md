# Free energy of the 1+1 directed polymer at high temperature

In dimension $1 + 1$ the gap between the annealed and the quenched free energy is of order $\beta^4$ as $\beta \downarrow 0$, with a logarithmic correction in one direction for a general environment and none for a Gaussian one.

Let $d = 1$ and let $(\omega(i, x))$ be i.i.d., centred, of unit variance, with $\lambda(\beta') = \log \mathbb{E}[e^{\beta' \omega(1,0)}] < \infty$ for every $0 \le \beta' \le B$, some $B > 0$. Write $\Delta(\beta) := \lambda(\beta) - p(\beta) \ge 0$ for the gap at the quenched free energy $p(\beta)$.

**Theorem (general environment).** There are constants $c > 0$ and $\beta_0 > 0$, depending on the law of the environment, such that for every $0 < \beta \le \beta_0$,

$$
c\, \beta^4 \ \le\ \Delta(\beta) \ \le\ \frac{1}{c}\, \beta^4 \bigl[1 + (\log \beta)^2\bigr].
$$

**Theorem (Gaussian environment).** If the environment is standard Gaussian there is a constant $c > 0$ such that for every $0 < \beta \le 1$,

$$
c\, \beta^4 \ \le\ \Delta(\beta) \ \le\ \frac{1}{c}\, \beta^4 ,
$$

so $\Delta(\beta) \asymp \beta^4$ as $\beta \downarrow 0$.

Since the gap is non-decreasing in $\beta$, a strictly positive value at small $\beta$ gives one at every $\beta > 0$ at which $\lambda(\beta)$ is finite: the critical inverse temperature for very strong disorder vanishes, $\bar\beta_c(1) = 0$. Because a positive gap forces the normalized partition function to vanish, the one for strong disorder vanishes too, $\beta_c(1) = 0$. The source records that $\bar\beta_c(1) = 0$ was first proved by Comets and Vargas, and sharpens it to the rate above.

The lower bound on $\Delta$ is a fractional moment estimate in which the single-scale criterion is replaced by a coarse-graining over corridors: the trajectory is classified by the intervals of width $\sqrt{n}$ it occupies at the times $n, 2n, \dots$, and the partition function is split along that classification. The scale is $n \asymp \beta^{-4}$, and the exponent may then be fixed at $\theta = 1/2$ rather than pushed towards one, which is what removes a logarithmic factor the cruder argument carries.

## Remarks

The source's claims beyond the statement above. Of the logarithmic factor it writes (p. 3): "We believe that the logarithmic factor in the lower bound is an artifact of the method. In fact, by using replica-coupling, we have been able to get rid of it in the Gaussian case." Its lower bound on $p(\beta)$ is the upper bound on $\Delta(\beta)$ above.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): the partition function and its normalization
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): the quenched free energy, its monotonicity in $\beta$, and that a positive gap forces $W_N \to 0$

## Proof depends on

- [Fractional moment bound on the free-energy gap](fractional-moment-bound-on-the-free-energy-gap.md): the fractional moment bound on $\Delta(\beta)$

## Sources

- H. Lacoin, "New bounds for the free energy of directed polymers in dimension $1 + 1$ and $1 + 2$", *Communications in Mathematical Physics* 294 (2010), 471–503, [doi:10.1007/s00220-009-0957-3](https://doi.org/10.1007/s00220-009-0957-3): Theorems 1.4 and 1.5, with the environment condition (1.4), proved in §3 and §§5–6, with Proposition 1.3, p. 3, for the almost-sure limit and its monotonicity in $\beta$ under (1.4); numbering as read in [arXiv:0901.0699v3](https://arxiv.org/abs/0901.0699v3), the author's final version accepted for publication; the published edition was not read. The source writes $p(\beta)$ for $-\Delta(\beta)$.
