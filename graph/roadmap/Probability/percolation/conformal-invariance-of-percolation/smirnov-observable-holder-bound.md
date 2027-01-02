# Box-crossing control of Smirnov's separation observables

Use the [three-marked Jordan domain and its uniformly converging discrete approximations](smirnov-color-switching-separation.md). For each compact $K\subset D$, there is $C_K<\infty$ such that, with $\varepsilon>0$ the exponent of the [annulus-crossing bound](independent-fourfold-circuit-scales-give-a-power-bound.md), the directed difference event at neighboring triangle centers in $K$ satisfies $P^\delta_\beta(z,\eta)\le C_K\delta^\varepsilon$ at sufficiently small mesh. This bounds the event itself, not only the difference of two probabilities.

For boundary control use the continuous interpolants $g^\delta_\beta$ on $\overline D$: extend to hexagonal vertices outside the discrete domain by a closest hexagonal vertex inside it, then interpolate linearly. These interpolants form a bounded equicontinuous family. If $J_\beta$ is the closed arc opposite $a_\beta$, then

$$
\lim_{r\downarrow0}\ \limsup_{\delta\downarrow0}\
\sup_{\substack{z\in\overline D\\\operatorname{dist}(z,J_\beta)\le r}}
\left(g^\delta_\beta(z)+\left|1-g^\delta_{\tau\beta}(z)-g^\delta_{\tau^2\beta}(z)\right|\right)=0.
$$

Thus boundary values pass to uniform subsequential limits, including when the argument of an interpolant approaches a boundary marking with the mesh.

## Depends on

- [Smirnov's separation events and color-switching identity](smirnov-color-switching-separation.md)
- [Annulus-crossing bound for critical triangular site percolation](independent-fourfold-circuit-scales-give-a-power-bound.md), for the exponent $\varepsilon$.

## Proof depends on

- [Annulus-crossing bound for critical triangular site percolation](independent-fourfold-circuit-scales-give-a-power-bound.md)

## Sources

- N. Sun, [*Conformally invariant scaling limits in planar critical percolation*](https://doi.org/10.1214/11-PS180), *Probability Surveys* 8 (2011), 155–209, Theorem 3.7 and Proposition 3.8, pp. 173–175, and §3.4, p. 178, for interpolation, equicontinuity, and passage of boundary condition (ii) in Lemma 3.11 by the annulus estimate.
- S. Smirnov, [*Critical percolation in the plane*](https://arxiv.org/abs/0909.4499v1), author preprint dated November 15, 2001, §2, Lemma 2.2, equations (6)–(7), and Remark 7, for the Hölder and boundary estimates.
