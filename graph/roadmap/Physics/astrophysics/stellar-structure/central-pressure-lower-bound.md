# Lower bound on the central pressure of a star

Any spherical star of mass $M$ and radius $R$ in hydrostatic equilibrium has central pressure greater than $GM^2/(8\pi R^4)$, whatever its density profile.

Let $R > 0$ and let $\rho : [0, R] \to [0, \infty)$ be continuous with mass function $m(r) = \int_0^r 4\pi s^2\rho(s)\,ds$ and total mass $M = m(R) > 0$. Let the pressure $P : [0, R] \to \mathbb R$ be continuously differentiable (one-sided at the ends), with $P(R) = 0$ and hydrostatic equilibrium

$$
\frac{dP}{dr} = -\frac{G\,m(r)\,\rho(r)}{r^2}, \qquad 0 < r \le R,
$$

where $G > 0$ is the gravitational constant.

**Theorem.** The central pressure satisfies

$$
P(0) > \frac{GM^2}{8\pi R^4}.
$$

The bound uses no equation of state and no monotonicity of $\rho$.

## Remarks

**The source's claims beyond the statement above.** After Eq. (2.16), Pols writes (Section 2.2) that, unlike eq. (2.14), this bound is mathematically rigorous, holding for every star that is in hydrostatic equilibrium whatever else is true of it, and in particular however its density is distributed, and that for the Sun it gives $P_c > 4.4 \times 10^{14}$ dyn/cm$^2$.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Section 2.2, Eqs. (2.15)–(2.16).
- Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, [lecture list](https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html), Lecture 3: the minimum value for the central pressure of a star.
