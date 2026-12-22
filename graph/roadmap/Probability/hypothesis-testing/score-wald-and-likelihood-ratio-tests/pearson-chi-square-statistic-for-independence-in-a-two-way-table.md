# Pearson's chi-square statistic for independence in a two-way table

Let $r, s \ge 1$ and let $(\nu_{ij})$, $1 \le i \le r$, $1 \le j \le s$, be a table of nonnegative integers with total $n = \sum_{i,j} \nu_{ij}$, row totals $\nu_{i\cdot} = \sum_j \nu_{ij}$ and column totals $\nu_{\cdot j} = \sum_i \nu_{ij}$. The page assumes that every row total and every column total is positive. Pearson's chi-square statistic for independence of the table is

$$\chi^2 = n \sum_{i=1}^{r} \sum_{j=1}^{s} \frac{\left(\nu_{ij} - \nu_{i\cdot}\nu_{\cdot j}/n\right)^2}{\nu_{i\cdot}\,\nu_{\cdot j}},$$

that is, [Pearson's chi-square statistic](pearson-s-chi-square-goodness-of-fit-test/pearson-statistic.md) $\sum_{i,j} (\nu_{ij} - n\hat p_{ij})^2/(n\hat p_{ij})$ of the $rs$ counts $\nu_{ij}$ with $n$ observations against the cell probabilities $\hat p_{ij} = \hat p_{i\cdot}\,\hat p_{\cdot j}$, where $\hat p_{i\cdot} = \nu_{i\cdot}/n$ and $\hat p_{\cdot j} = \nu_{\cdot j}/n$ are the frequency ratios of the margins.

## Depends on

- [Pearson's chi-square statistic](pearson-s-chi-square-goodness-of-fit-test/pearson-statistic.md)

## Sources

- H. Cramér, *Mathematical Methods of Statistics*, Princeton University Press, 1946, §30.5: the table and its totals (Table 30.5.1, p. 442), and the substitution of the margin frequency ratios into $\chi^2 = \sum_{i,j} (\nu_{ij} - np_{i\cdot}p_{\cdot j})^2/(np_{i\cdot}p_{\cdot j})$, which gives equation (30.5.1), pp. 442–443.
