# Integrals against a measure composed with a kernel

For a measure $\mu$ on $X$, a kernel
$\kappa$ from $X$ to $Y$, and a function $f : Y \to \mathbb R$ integrable for `μ.bind κ`,
$\int f\, d(\mu.\mathrm{bind}\,\kappa) = \int \big(\int f\, d\kappa(x)\big)\, d\mu(x)$.

## Sources

- derived here, from Mathlib's `ProbabilityTheory.Kernel.integral_comp`, the same identity for a composition of two kernels.
