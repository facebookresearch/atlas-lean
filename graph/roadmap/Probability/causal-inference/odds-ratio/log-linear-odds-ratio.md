# The log odds ratio and the interaction term of a log-linear model

Let $0 < p_1, p_2 < 1$,
$\alpha = \log\frac{p_1(1-p_2)}{p_2(1-p_1)}$ and $s_1, s_2 > 0$. Then:

- the $2 \times 2$ table with rows $(s_1 p_1, s_1(1 - p_1))$ and $(s_2 p_2, s_2(1 - p_2))$ has log
  odds ratio $\alpha$;
- for every $2 \times 2$ table $(\mu_{ij})_{i,j \in \{1,2\}}$ of positive reals and all reals
  $\lambda$, $\lambda^A_i$, $\lambda^B_j$, $\lambda^{AB}_{ij}$ with
  $\log\mu_{ij} = \lambda + \lambda^A_i + \lambda^B_j + \lambda^{AB}_{ij}$ for all $i, j$, the log
  odds ratio $\log\frac{\mu_{11}\mu_{22}}{\mu_{12}\mu_{21}}$ is
  $\lambda^{AB}_{11} + \lambda^{AB}_{22} - \lambda^{AB}_{12} - \lambda^{AB}_{21}$;
- under the sum-to-zero constraints, $\sum_j \lambda^{AB}_{ij} = 0$ for each $i$ and
  $\sum_i \lambda^{AB}_{ij} = 0$ for each $j$, $\lambda^{AB}_{11}$ is a quarter of the log odds
  ratio;
- under the indicator coding, $\lambda^{AB}_{ij} = 0$ unless $i = j = 1$, $\lambda^{AB}_{11}$ is the
  log odds ratio.

## Sources

- K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section "The parameter", which relates the log odds ratio (1) to the row-column interaction parameter of log-linear models on a $2 \times 2$ table; the identities and their proofs are derived here.
- A. Agresti, *Categorical Data Analysis*, 2nd ed., Wiley (2002), Section 8.1 (not read; unverified).
