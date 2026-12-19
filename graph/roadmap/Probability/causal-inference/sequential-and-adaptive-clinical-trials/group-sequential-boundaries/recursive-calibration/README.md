# Recursive stopping-boundary calibration for Type I error control

The centered [canonical Gaussian law](../canonical-joint-normal-information-time-statistics.md) at strictly increasing deterministic information times has a recursive formula for the probability of continuing to the next look. First-crossing probabilities use the continuation density without normalizing it. They can be added across looks because no path has two first crossings.

- [Gaussian recursion for the continuation density](gaussian-continuation-density-recursion.md)
- [Mass of the Gaussian continuation density](gaussian-continuation-density-mass.md)
- [Existence and uniqueness of calibrated Gaussian boundaries](exact-gaussian-boundary-spending.md) (remaining proof prerequisites)

The schedule is deterministic. The statements do not establish calibration at observation times selected using the observed process.

## Sources

- StataCorp, [*Stata 18 Adaptive Designs: Group Sequential Trials Reference Manual*](https://www.stata.com/manuals18/adapt.pdf), `gsbounds`, “Methods and formulas,” pp. 68–70, for the canonical joint law, first-crossing probabilities, recursive integration and the error-spending equations.
- K. K. G. Lan and D. L. DeMets, [*Discrete sequential boundaries for clinical trials*](https://doi.org/10.1093/biomet/70.3.659), *Biometrika* 70 (1983), 659–663, §2; not inspected here.
- P. Armitage, C. K. McPherson, and B. C. Rowe, [*Repeated significance tests on accumulating data*](https://doi.org/10.2307/2343787), *Journal of the Royal Statistical Society: Series A* 132 (1969), 235–244; the full article was not inspected here.
- C. Jennison and B. W. Turnbull, [*Group Sequential Methods with Applications to Clinical Trials*](https://doi.org/10.1201/9780367805326), Chapman & Hall/CRC (2000), Chapters 7 and 19; the book was not inspected here.
