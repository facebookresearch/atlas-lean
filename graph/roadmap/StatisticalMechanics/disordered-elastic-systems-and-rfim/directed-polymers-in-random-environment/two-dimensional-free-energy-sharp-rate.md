# Sharp high-temperature rate for the 1+2 directed polymer

In dimension $1 + 2$ the logarithm of the free-energy gap is asymptotically $-\pi/\beta^2$ as the temperature rises, which fixes the constant that the earlier stretched bounds left open.

Let $d = 2$ and let $(\omega(i, x))_{i \ge 1,\, x \in \mathbb{Z}^2}$ be i.i.d., centred, of unit variance, with $\lambda(\beta') = \log \mathbb{E}[e^{\beta' \omega(1,0)}] < \infty$ for every $\beta'$ in a neighbourhood of $0$. Write $\Delta(\beta) := \lambda(\beta) - p(\beta) \ge 0$ for the gap at the quenched free energy.

**Theorem.**

$$
\lim_{\beta \downarrow 0} \beta^2 \log \Delta(\beta) = -\pi .
$$

So the gap is $\exp(-(\pi + o(1))/\beta^2)$, which identifies the constant and the power left open by bounds whose exponents differ by a factor $\beta^{-2}$.

The lower bound on $\Delta$ is the fractional moment estimate with a sharpened change of measure, following the treatment of the critical point shift for disordered pinning at marginality; the upper bound is a second-moment estimate together with concentration. The constant $\pi$ enters through the expected number of collisions of two independent simple random walks on $\mathbb{Z}^2$, which grows like $(\log N)/\pi$.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): the partition function and its normalization
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): the quenched free energy and the annealed bound

## Proof depends on

- [Fractional moment bound on the free-energy gap](fractional-moment-bound-on-the-free-energy-gap.md): the fractional moment bound on $\Delta(\beta)$

## Sources

- Q. Berger and H. Lacoin, "The high-temperature behavior for the directed polymer in dimension $1 + 2$", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 53 (2017), 430–450, [doi:10.1214/15-AIHP721](https://doi.org/10.1214/15-AIHP721): Theorem 1.1, with the environment condition (1.2), its fractional moment step (2.1)–(2.2) and its Proposition 2.1, the estimate on the half-moments of the coarse-grained pieces; numbering as read in [arXiv:1506.09055v1](https://arxiv.org/abs/1506.09055v1), the only version, which predates publication; the published edition was not read. The source writes $\Delta F(\beta)$ for $\Delta(\beta)$.
