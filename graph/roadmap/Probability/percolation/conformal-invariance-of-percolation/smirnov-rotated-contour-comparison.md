# Rotated contour comparison for Smirnov's observables

Use the [Smirnov observable setup](smirnov-color-switching-separation.md). Let $\Gamma$ be a counterclockwise triangular contour of length $\ell$ made of triangular-lattice edges in the discrete domain. For an oriented edge $e=(e^-,e^+)$ let $z(e)$ be the hexagonal-lattice vertex immediately to its left, that is, the center of the triangle to the left of $e$. In this convention the discrete contour sum is

$$
I^\delta_\Gamma H = \sum_{e\in\Gamma} H(z(e))(e^+-e^-).
$$

With the exponent $\varepsilon>0$ from the annulus estimate, for each compact $K\subset D$ there is a constant $C_K$ independent of the mesh such that every such contour in $K$ at sufficiently small mesh satisfies

$$
\left|I^\delta_\Gamma H^\delta_{\tau\beta}
      -\tau I^\delta_\Gamma H^\delta_\beta\right|
\le C_K\ell\delta^\varepsilon .
$$

In particular the error vanishes for discrete contours approximating a fixed interior triangle with bounded lengths.

## Depends on

- [Smirnov's separation events and color-switching identity](smirnov-color-switching-separation.md)
- [Annulus-crossing bound for critical triangular site percolation](independent-fourfold-circuit-scales-give-a-power-bound.md), for the exponent $\varepsilon$.

## Proof depends on

- [Box-crossing control of Smirnov's separation observables](smirnov-observable-holder-bound.md)

## Sources

- N. Sun, [*Conformally invariant scaling limits in planar critical percolation*](https://doi.org/10.1214/11-PS180), *Probability Surveys* 8 (2011), 155–209, §3.3.2, Proposition 3.10, p. 177, for this contour sum and estimate.
- S. Smirnov, [*Critical percolation in the plane*](https://arxiv.org/abs/0909.4499v1), author preprint dated November 15, 2001, §2, Lemma 2.3, for the rotated comparison with its triangle-center contour convention.
