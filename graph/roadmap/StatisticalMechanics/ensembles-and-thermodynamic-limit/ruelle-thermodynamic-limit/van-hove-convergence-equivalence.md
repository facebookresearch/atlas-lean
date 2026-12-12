# Van Hove convergence equivalence

Van Hove convergence of bounded domains, equivalently via boundary collars.
For `d ≥ 1` and a sequence of bounded Lebesgue-measurable sets of positive volume
in `ℝ^d` (Lebesgue-measurable as `NullMeasurableSet` with respect to `volume`),
convergence to infinity in the sense of Van Hove — diverging volume with vanishing
relative boundary layer for every cube side `a > 0` — holds if and only if the volume
diverges and the relative volume of every fixed-width collar `∂_r Λ_n` vanishes.
Sequences are indexed from `0`; the limits are unaffected. Volumes in ratios are
real-valued via `ENNReal.toReal`.

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969, Chapter 2, Definition 2.1.1, https://doi.org/10.1142/4090; M. E. Fisher, "The free energy of a macroscopic system", *Archive for Rational Mechanics and Analysis* 17 (1964), 377–410, §2, https://doi.org/10.1007/BF00250473.
