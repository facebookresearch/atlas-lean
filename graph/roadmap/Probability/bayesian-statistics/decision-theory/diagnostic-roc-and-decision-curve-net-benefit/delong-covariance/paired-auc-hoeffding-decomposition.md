# Hoeffding decomposition of the paired empirical AUCs

In the independent case and control samples with $n_1,n_0\ge 1$ of the [paired AUC projection components](paired-auc-projection-components.md), use $H$, $A$, $B$, $\theta$ and $\widehat\theta$ as defined there. Let
$D(x,y)=H(x,y)-A(x)-B(y)+\theta$. Then

$$\widehat\theta-\theta=
\frac1{n_1}\sum_i (A(X_i)-\theta)
+\frac1{n_0}\sum_j (B(Y_j)-\theta)
+\frac1{n_1n_0}\sum_{i,j}D(X_i,Y_j).$$

The sums range over the case and control observations. All vector summands are centered.
For any two distinct summands, each coordinate of one is uncorrelated with each coordinate of the other.

## Sources

- J. Xu, “On the bias in the AUC variance estimate,” [*Pattern Recognition Letters* 178 (2024), 62–68](https://pmc.ncbi.nlm.nih.gov/articles/PMC10768968/) (author manuscript), §3.4, (22)–(24) and the paragraph after (24): decomposition and uncorrelated summands, stated for one AUC; §3.3, (20)–(21) and Table 2: the paired-coordinate interaction and cross moments.

## Depends on

- [Paired AUC projection components](paired-auc-projection-components.md)

## Proof depends on

- [Conditional expectation given a function](../../../../foundations/conditional-expectation/cond-exp-ae-eq-cond-exp-given-fun.md)
- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Independence implies zero covariance](../../../../moments/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)
