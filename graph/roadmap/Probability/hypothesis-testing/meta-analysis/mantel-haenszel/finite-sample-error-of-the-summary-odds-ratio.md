# Finite-sample error of the Mantel–Haenszel summary odds ratio

Take $K\ge 1$ independent $2\times 2$ tables with the fixed-margin conditional law and a
common odds ratio $\psi>0$. In table $i$ let $A_i,B_i$ count exposed and unexposed cases,
$C_i,D_i$ exposed and unexposed noncases. Its total is an integer $T_i\ge 2$. Both row totals
and both column totals are fixed and at least $\delta T_i$, where $0<\delta\le 1/2$ is the
same for all tables. Write

$$
H=\sum_{i=1}^K T_i,\qquad P=\sum_{i=1}^K \frac{A_iD_i}{T_i},\qquad
Q=\sum_{i=1}^K \frac{B_iC_i}{T_i}.
$$

Let $R=P/Q$ when $Q>0$ and $R=0$ otherwise. For every $\varepsilon>0$, set
$b=\delta^2\varepsilon/[4(1+\psi+\varepsilon)]$. Then

$$
\Pr\bigl(Q=0\ \text{or}\ |R-\psi|\ge\varepsilon\bigr)
\le \frac{\psi\max(1,\psi)}{b^2 H}.
$$

## Depends on

- [Conditional law of the exposed-case count](conditional-law.md)
- [Mantel–Haenszel summary odds ratio](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/summary-odds-ratio.md)

## Proof depends on

- [Lower bound on the cross-product contrast under interior margins](cross-product-contrast-lower-bound-from-sum.md)
- [Moments of the stratified cross-product contrast](contrast-moments.md)
- [Chebyshev's inequality](../../../moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Expansion

Check the argument in the change description against the fixed-margin contrast variance bound.

## Sources

The linked conditional law and summary odds ratio specify the model and estimator. The error estimate is derived here.
