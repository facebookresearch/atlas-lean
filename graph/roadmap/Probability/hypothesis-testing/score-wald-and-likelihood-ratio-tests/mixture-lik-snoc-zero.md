# A class with proportion zero leaves a mixture unchanged

For proportions
$w_0, \dots, w_{K-1}$, class parameters $\theta_0, \dots, \theta_{K-1}$, any further parameter
$\theta'$ and any observation $x$, the mixture with the extra class $(0, \theta')$ has the same
likelihood: $\sum_{k < K} w_k f(\theta_k, x) + 0 \cdot f(\theta', x)$.

## Sources

- S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M2a adds a class to M1a, M8 adds a class to M7).
