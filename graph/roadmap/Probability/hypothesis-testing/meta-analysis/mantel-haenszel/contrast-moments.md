# Moments of the stratified cross-product contrast

Take $K\ge 1$ independent tables under the [conditional law](conditional-law.md) with common
$\psi>0$, fixed integer totals $T_i\ge 2$, case counts $N_i$ and exposed counts $M_i$ between
$0$ and $T_i$ inclusive. In table $i$, $A_i$ counts exposed cases, $B_i=N_i-A_i$,
$C_i=M_i-A_i$ and $D_i=T_i-N_i-M_i+A_i$. Set

$$F_i=A_iD_i-\psi B_iC_i,\qquad U=\sum_{i=1}^K F_i/T_i.$$

Under this fixed-margin distribution, $\mathbb E F_i=0$ for each $i$, and

$$\mathbb E U=0,\qquad \operatorname{Var}(U)\le \psi\max(1,\psi)\sum_{i=1}^K T_i.$$

Under the null $\psi=1$, write

$$e_i=\frac{N_iM_i}{T_i},\qquad v_i=\frac{N_i(T_i-N_i)M_i(T_i-M_i)}{T_i^2(T_i-1)}.$$

Then $U=\sum_i(A_i-e_i)$, and the sum of exposed-case counts has exact conditional moments

$$\mathbb E\Big[\sum_i A_i\Big]=\sum_i e_i,\qquad
\operatorname{Var}\Big(\sum_i A_i\Big)=\operatorname{Var}(U)=\sum_i v_i.$$

These equalities include the case of zero total variance.

## Depends on

- [Conditional law of the exposed-case count](conditional-law.md)
- [Fixed-margin null expectation](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/expected-count.md)
- [Fixed-margin null variance](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/count-variance.md)

## Proof depends on

- [Observed minus expected](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/sub-expected-count.md)
- [Hypergeometric mean](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/sum-mul-hypergeometric-real.md)
- [Hypergeometric variance](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/sum-sq-sub-mean-mul-hypergeometric-real.md)
- [Variance of a finite sum](../../../moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)

## Expansion

Separate the one-table shift identity, the second-moment bound, and the exact null moments of the independent sum.

## Sources

The linked expectation and variance formulas specify the null centering and scale. The contrast moments and their null specialization are derived here.
