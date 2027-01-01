# Finite-radius neutron-star models and the maximum-mass problem

For a cold fluid whose low-density adiabatic index is bounded below by a constant greater than $4/3$, the regular spherical equilibria described below have finite radius. This does not determine whether their masses have a finite supremum, whether a star attains it, or which equilibria are radially stable.

**Model.** A static, spherically symmetric, cold perfect-fluid star in general relativity obeys the Tolman–Oppenheimer–Volkoff equations

$$
\frac{dP}{dr} = -\frac{G\big(\varepsilon + P\big)\big(m c^2 + 4\pi r^3P\big)}{c^4\,r^2\big(1 - 2Gm/(rc^2)\big)}, \qquad \frac{dm}{dr} = \frac{4\pi r^2\varepsilon}{c^2},
$$

with $m(0) = 0$, central pressure $P(0) = p_c > 0$, energy density $\varepsilon$ and pressure $P$. For each central particle density $n_c>0$, set $p_c=p(n_c)$; the central pressure therefore lies in the range of the equation of state. The surface radius $R$ is the first zero of $P$, and the gravitational mass is $M=m(R)$.

**Equation-of-state class $\mathcal E$.** The pressure is a continuously differentiable function $p(n)$ of the particle density $n \ge 0$ with (i) $p(n) > 0$ for $n > 0$; (ii) $p$ increasing; (iii) a constant $\gamma_1 > 4/3$ with $\gamma(n) = n\,p'(n)/p(n) \ge \gamma_1$ for all small enough $n > 0$; (iv) rest-mass energy per particle $e_0 > 0$. The energy density is $\varepsilon(n) = n e_0 + n\int_0^n p(\nu)\,\nu^{-2}\,d\nu$ (isentropic fluid), and $P$ and $\varepsilon$ are related through $n$.

**Statement.**

1. **Finite-radius equilibrium.** For $p \in \mathcal E$ and each admissible $p_c=p(n_c)$ with $n_c>0$, there is a unique continuously differentiable regular solution; it has finite radius $R(p_c)$, and $2Gm(r)/(rc^2) < 8/9$ for $0 < r < R(p_c)$. This defines the mass function $p_c \mapsto M(p_c)$.
2. **Mass bound.** For equations of state fixed below a matching energy density $\varepsilon_0$ and causal above it, which assumptions on the equation of state and the central pressures give a finite upper bound on the masses? How does the bound depend on the matching data?
3. **Attainment.** For a fixed equation of state, is the supremum of $M(p_c)$ over admissible central pressures attained at a finite $p_c$?
4. **Radial stability.** Along a specified equilibrium family, under which hypotheses does the number of unstable radial modes change at a turning point of $M(p_c)$?

## Depends on


- [Matched core equations of state with a sound-speed bound](matched-core-equation-of-state.md)

## Proof depends on

- [Regular-centre solutions of the Tolman–Oppenheimer–Volkoff equations](regular-centre-solution-of-the-tov-equations.md)
- [Tolman–Oppenheimer–Volkoff stars with stiff low-density matter have finite radius](tov-stars-with-stiff-low-density-matter-have-finite-radius.md)
- [Local Buchdahl bound for Tolman–Oppenheimer–Volkoff stars](local-buchdahl-bound-for-tov-stars.md)

## Expansion

- **Finite-radius equilibrium (part 1).** The proof separates local existence and uniqueness at a regular center (Chavez Nambo and Sarbach, Theorem 2), exclusion of infinite radius under the low-density hypothesis (Theorem 3), and the interior compactness bound $2Gm/(rc^2)<8/9$, which keeps the TOV denominator from vanishing before the surface (Theorem 4). The low-density threshold $\gamma_1>4/3$ corresponds to a polytropic index below $3$; the Newtonian threshold of index below $5$ is not the relativistic result.
- **Mass bound (part 2).** The linked definition specifies the envelope relation, matching density, and core derivative constraints. A uniform bound still requires a theorem specifying the admissible equations of state and central pressures, and explaining how the bound depends on the matching data. Finite radius at each central pressure does not by itself bound the masses uniformly. The $3.2$ solar-mass value reported by Rhoades and Ruffini pertains to their matching assumptions, not to all of $\mathcal E$.
- **Attainment (part 3).** For a fixed equation of state, study continuity and the limiting masses at the ends of the admissible pressure range to decide whether a finite supremum is attained. A continuity argument for $M(p_c)$ also needs control at the endpoints of the admissible pressure range before it can establish an interior maximizer.
- **Radial stability (part 4).** The radial pulsation operator and its center and surface boundary conditions must be specified. A turning-point theorem for the chosen family is needed to relate changes in the number of unstable modes to extrema of the mass curve.
- **TOV equations.** Derive the equilibrium equations from the static, spherically symmetric Einstein equations with a perfect-fluid source.

The Chandrasekhar mass of an ideal white dwarf is a Newtonian, electron-supported analogue, not a dependency. The maximum mass of real neutron stars depends on the dense-matter equation of state; the cited lecture notes give a probable range of 2 to 3 solar masses.

## Sources

- E. Chavez Nambo and O. Sarbach, "Static spherical perfect fluid stars with finite radius in general relativity: a review", *Revista Mexicana de Física E* 18 (2021), 020208, arXiv:2010.02859v2, Section II D (conditions (i)–(iv)), Theorem 2, Theorem 3 and Theorem 4. [arXiv:2010.02859v2](https://arxiv.org/abs/2010.02859v2)
- J. R. Oppenheimer and G. M. Volkoff, "On Massive Neutron Cores", *Physical Review* 55 (1939), 374–381. [doi:10.1103/PhysRev.55.374](https://doi.org/10.1103/PhysRev.55.374)
- C. E. Rhoades and R. Ruffini, "Maximum Mass of a Neutron Star", *Physical Review Letters* 32 (1974), 324–327 (abstract: $3.2$ solar masses under the paper's assumptions). [doi:10.1103/PhysRevLett.32.324](https://doi.org/10.1103/PhysRevLett.32.324)
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 12–13](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter12-13.pdf), Section 13.2: the maximum neutron-star mass is uncertain but probably 2–3 solar masses.
