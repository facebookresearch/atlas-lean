# Geweke's additive decomposition of total linear dependence

Total linear dependence between two vector time series decomposes additively into nonnegative directional Granger causalities from $Y$ to $X$ and from $X$ to $Y$ plus nonnegative instantaneous innovation feedback.

**Theorem (Geweke 1982).** Under the hypotheses of Geweke's time-domain Granger causality definition (with $\Sigma_{XX}^r, \Sigma_{YY}^r, \Sigma \succ 0$):

1. **Nonnegativity:** $F_{Y \to X} \ge 0$, $F_{X \to Y} \ge 0$, and $F_{X \cdot Y} \ge 0$.
2. **Exact additive decomposition:**

$$
F_{X,Y} = F_{Y \to X} + F_{X \to Y} + F_{X \cdot Y}.
$$

3. **Vanishing characterizations:** For a stable causal $\mathrm{MVAR}(p)$ process with block-partitioned lag matrices $A_k = \begin{pmatrix} A_{11,k} & A_{12,k} \\ A_{21,k} & A_{22,k} \end{pmatrix}$, $F_{Y \to X} = 0$ if and only if $A_{12,k} = 0$ for every $k \in \{1, \dots, p\}$, and $F_{X \cdot Y} = 0$ if and only if $\Sigma_{12} = 0$.

**Proof sketch.** The additive identity is immediate from expanding logarithms of the determinant products. Because projecting $X_t$ onto the larger closed linear span $\overline{\operatorname{span}}\{Z_{t-k} : k \ge 1\}$ reduces the prediction error in the Loewner order ($\Sigma_{11} \preceq \Sigma_{XX}^r$), $\det \Sigma_{11} \le \det \Sigma_{XX}^r$ with equality iff $\Sigma_{11} = \Sigma_{XX}^r$, i.e. iff the optimal $X$-predictor places zero weight on past $Y$ ($A_{12,k} = 0$ for all $k$). By the Schur complement determinant identity, $\det\Sigma = \det\Sigma_{11}\,\det(\Sigma_{22} - \Sigma_{21}\Sigma_{11}^{-1}\Sigma_{12}) \le \det\Sigma_{11}\,\det\Sigma_{22}$ with equality iff $\Sigma_{21}\Sigma_{11}^{-1}\Sigma_{12} = 0$, i.e. $\Sigma_{12} = 0$.

## Depends on

- [Geweke time-domain linear Granger causality and instantaneous feedback](time-domain-geweke-granger-causality.md)

## Proof depends on

- [Geweke time-domain linear Granger causality and instantaneous feedback](time-domain-geweke-granger-causality.md)
- [Fischer's determinant inequality](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/fischer-s-determinant-inequality/fischer-det-from-blocks-le.md)
- [Equality case of Fischer's inequality](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/fischer-s-determinant-inequality/fischer-det-from-blocks-eq-iff.md)
- [Schur complement of a positive-definite block matrix is positive definite](../../../LinearAlgebra/positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-def.md)

## Sources

- J. Geweke, "Measurement of linear dependence and feedback between multiple time series", *Journal of the American Statistical Association* 77(378) (1982), 304–313, Section 2, Equations (2.6)–(2.9), [doi:10.1080/01621459.1982.10477803](https://doi.org/10.1080/01621459.1982.10477803).
- L. Barnett and A. K. Seth, "The MVGC multivariate Granger causality toolbox: A new approach to Granger-causal inference", *Journal of Neuroscience Methods* 223 (2014), 50–68, Section 2, [doi:10.1016/j.jneumeth.2013.10.018](https://doi.org/10.1016/j.jneumeth.2013.10.018).
