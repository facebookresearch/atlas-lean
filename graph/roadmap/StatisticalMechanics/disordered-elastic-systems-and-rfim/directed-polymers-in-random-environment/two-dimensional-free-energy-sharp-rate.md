# Sharp high-temperature rate for the 1+2 directed polymer

In dimension $1 + 2$ the logarithm of the free-energy gap is asymptotically $-\pi/\beta^2$ as the temperature rises, which fixes the constant that the earlier stretched bounds left open.

Let $d = 2$, with the environment and the notation of [the one-dimensional page](one-dimensional-free-energy-fourth-power.md), and write $\Delta(\beta) := \lambda(\beta) - p(\beta) \ge 0$.

**Theorem.**

$$
\lim_{\beta \downarrow 0} \beta^2 \log \Delta(\beta) = -\pi .
$$

This improves both bounds of [the previous page](two-dimensional-very-strong-disorder.md), whose exponents differ by a factor $\beta^{-2}$, and it identifies the constant: the gap is $\exp(-(\pi + o(1))/\beta^2)$.

The proof keeps the fractional moment and coarse-graining scheme and sharpens the change of measure, following the treatment of the critical point shift for disordered pinning at marginality. The constant $\pi$ enters through the local central limit theorem for the simple random walk on $\mathbb{Z}^2$.

## Depends on

- [Very strong disorder for the 1+2 directed polymer at every temperature](two-dimensional-very-strong-disorder.md): the free-energy gap in the plane and its stretched bounds

## Proof depends on

- [Fractional moment with change of measure and a finite-volume criterion](fractional-moment-change-of-measure-criterion.md): the fractional moment method with a tilted environment

## Sources

- Q. Berger and H. Lacoin, "The high-temperature behavior for the directed polymer in dimension $1 + 2$", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 53 (2017), 430–450, [doi:10.1214/15-AIHP721](https://doi.org/10.1214/15-AIHP721): Theorem 1.1, with the fractional moment step as its Proposition 2.1, as read in the preprint [arXiv:1506.09055](https://arxiv.org/abs/1506.09055), whose numbering is used here; the published edition was not read. The source writes $\Delta F(\beta)$ for $\Delta(\beta)$.
