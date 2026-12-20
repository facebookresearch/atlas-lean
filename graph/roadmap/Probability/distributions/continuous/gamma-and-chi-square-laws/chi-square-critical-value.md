# Upper critical value of a chi-square law

For a natural number $p$ and a level $\alpha$,
the upper critical value $c_{p,\alpha}$ of the chi-square law $\chi^2_p$
(`ProbabilityTheory.chiSquareMeasure p`) is its $(1 - \alpha)$-quantile,
$c_{p,\alpha} = \inf \lbrace x \in \mathbb{R} : 1 - \alpha \le F_p(x) \rbrace$ for
$0 < \alpha < 1$, where $F_p$ is the cumulative distribution function of $\chi^2_p$
(`ProbabilityTheory.cdfQuantile (chiSquareMeasure p) (1 - α)`). For $\alpha \notin (0, 1)$ the
convention of `ProbabilityTheory.cdfQuantile` gives the value $0$.

## Sources

- S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models With Heterogeneous ω Across Sites", Table 3, note (critical values as chi-square quantiles, computed with `qchisq` in R).
