# Existence and uniqueness of calibrated Gaussian boundaries

Fix $K\ge1$ and deterministic information times $0=t_0<t_1<\cdots<t_K\le1$. Let $(Z_1,\ldots,Z_K)$ have the centered canonical joint Gaussian law at those times. Let $\alpha^*:[0,1]\to[0,\alpha]$ be strictly increasing with $\alpha^*(0)=0$ and $0<\alpha<1$, and define $\pi_k=\alpha^*(t_k)-\alpha^*(t_{k-1})$.

The remaining task is to establish that there exists a unique tuple of positive finite boundaries $c_1,\ldots,c_K$ with first-crossing probability $\pi_k$ at each look, and that $c_k$ only uses the information times through $t_k$. For a calibrated tuple the total rejection probability is $\sum_k\pi_k=\alpha^*(t_K)\le\alpha$. This task does not include a claim about observation times chosen from the same data.

## Depends on

- [Canonical joint-normal information-time test statistics](../canonical-joint-normal-information-time-statistics.md)
- [Alpha-spending function](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/group-sequential-designs-and-alpha-spending/is-alpha-spending-function.md)

## Proof depends on

- [Gaussian recursion for the continuation density](gaussian-continuation-density-recursion.md)
- [Mass of the Gaussian continuation density](gaussian-continuation-density-mass.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Expansion

Record a settling source or checked Lean statements for positivity of the recursively defined sub-density, continuity and strict decrease of its two-sided tail from full surviving mass to zero, and unique existence of a positive finite cutoff for every target in that open range. Use these to obtain the inductive construction and its dependence only on the time prefix. Do not infer an exact inverse-theorem statement from a numerical calibration procedure.

## Sources

- StataCorp, [*Stata 18 Adaptive Designs: Group Sequential Trials Reference Manual*](https://www.stata.com/manuals18/adapt.pdf), `gsbounds`, “Error-spending bounds,” p. 70, for the targets and sequential numerical calibration; not cited as a proof of the exact existence and uniqueness statement above.
