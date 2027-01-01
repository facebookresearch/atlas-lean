# Consistency with a fixed number of growing strata

Fix an integer $K\ge 1$, an odds ratio $\psi>0$ and a number $0<\delta\le 1/2$.
For each $n\ge 1$ take $K$ independent tables under the fixed-margin conditional law with
odds ratio $\psi$. In stratum $i$ let $A_{ni},B_{ni}$ count exposed and unexposed cases,
$C_{ni},D_{ni}$ exposed and unexposed noncases. The total $T_{ni}\ge 2$ tends to infinity
for each $i$ as $n\to\infty$. Each row total and each column total is fixed and at least
$\delta T_{ni}$. No independence across $n$ is required.

Put

$$
P_n=\sum_{i=1}^K \frac{A_{ni}D_{ni}}{T_{ni}},\qquad
Q_n=\sum_{i=1}^K \frac{B_{ni}C_{ni}}{T_{ni}}.
$$

Set $R_n=P_n/Q_n$ for $Q_n>0$ and $R_n=0$ otherwise. Then $\Pr(Q_n=0)\to0$ and
$R_n$ converges in probability to $\psi$: for each $\varepsilon>0$,
$\Pr(|R_n-\psi|\ge\varepsilon)\to0$.

## Depends on

- [Conditional law of the exposed-case count](conditional-law.md)
- [Mantel–Haenszel summary odds ratio](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/summary-odds-ratio.md)
- [Convergence in measure in the textbook ε-formulation](../../../convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [Finite-sample error of the Mantel–Haenszel summary odds ratio](finite-sample-error-of-the-summary-odds-ratio.md)

## Expansion

Check the deduction from the finite-sample estimate in the change description, keeping $\varepsilon$ fixed as $n$ grows.

## Sources

The linked conditional law and summary odds ratio specify the model and estimator. The probability limit is derived here.
