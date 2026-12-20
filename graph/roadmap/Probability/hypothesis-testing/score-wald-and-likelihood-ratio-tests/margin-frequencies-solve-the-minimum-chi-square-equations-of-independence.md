# Margin frequencies solve the modified minimum chi-square equations of the independence model

Let $r, s \ge 1$ and let $(\nu_{ij})$, $1 \le i \le r$, $1 \le j \le s$, be a table of nonnegative integers with total $n$, row totals $\nu_{i\cdot} = \sum_j \nu_{ij}$ and column totals $\nu_{\cdot j} = \sum_i \nu_{ij}$. The page assumes that every row total and every column total is positive. Give the cells the probabilities of independence, $p_{ij} = p_{i\cdot}\,p_{\cdot j}$, as functions of the $r + s - 2$ parameters $\alpha = (p_{1\cdot}, \dots, p_{r-1\,\cdot}, p_{\cdot 1}, \dots, p_{\cdot\,s-1})$, where $p_{r\cdot} = 1 - \sum_{i<r} p_{i\cdot}$ and $p_{\cdot s} = 1 - \sum_{j<s} p_{\cdot j}$. The page assumes that $\alpha$ ranges over the real vectors at which every $p_{i\cdot}$ and every $p_{\cdot j}$ is nonzero, where the equations below are defined. The modified minimum chi-square equations of this model,

$$\sum_{i=1}^{r} \sum_{j=1}^{s} \frac{\nu_{ij} - n p_{ij}}{p_{ij}} \, \frac{\partial p_{ij}}{\partial \alpha_k} = 0 \qquad (k = 1, \dots, r + s - 2),$$

are the equations

$$\sum_{j=1}^{s} \left( \frac{\nu_{ij}}{p_{i\cdot}} - \frac{\nu_{rj}}{p_{r\cdot}} \right) = 0 \quad (i = 1, \dots, r - 1), \qquad \sum_{i=1}^{r} \left( \frac{\nu_{ij}}{p_{\cdot j}} - \frac{\nu_{is}}{p_{\cdot s}} \right) = 0 \quad (j = 1, \dots, s - 1),$$

and they are solved by $p_{i\cdot} = \nu_{i\cdot}/n$ for $i = 1, \dots, r$ and $p_{\cdot j} = \nu_{\cdot j}/n$ for $j = 1, \dots, s$.

## Depends on

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Sources

- H. Cramér, *Mathematical Methods of Statistics*, Princeton University Press, 1946, §30.5, pp. 442–443: the parametrization by $r + s - 2$ of the constants $p_{i\cdot}$, $p_{\cdot j}$, the form the equations (30.3.3) take for it, and their solution; the equations (30.3.3) of the modified $\chi^2$ minimum method and their reduced form (30.3.3 a) are in §30.3, p. 426.
