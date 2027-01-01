# Higher criticism and the Ingster–Donoho–Jin detection boundary

In the sparse normal mixture model there is a sharp phase boundary $r = \rho^\ast(\beta)$ separating detectable from undetectable signals, and Tukey's higher criticism statistic attains it without knowing the sparsity or signal strength.

**Theorem (Ingster; Donoho–Jin).** Let $X_1, \dots, X_n$ be i.i.d. and consider testing $H_0 : X_i \sim N(0,1)$ against $H_1^{(n)} : X_i \sim (1 - \varepsilon_n) N(0,1) + \varepsilon_n N(\mu_n, 1)$ with $\varepsilon_n = n^{-\beta}$, $\tfrac12 < \beta < 1$, and $\mu_n = \sqrt{2 r \log n}$, $0 < r < 1$. Define the detection boundary

$$
\rho^\ast(\beta) = \begin{cases} \beta - \tfrac12, & \tfrac12 < \beta \le \tfrac34, \\ \bigl(1 - \sqrt{1 - \beta}\bigr)^2, & \tfrac34 < \beta < 1. \end{cases}
$$

If $r < \rho^\ast(\beta)$, the sum of type I and type II errors of every test tends to one. If $r > \rho^\ast(\beta)$, the test rejecting for large values of the higher criticism statistic

$$
\mathrm{HC}_n^\ast = \max_{1 \le i \le \alpha_0 n} \frac{\sqrt{n}\,\bigl(i/n - p_{(i)}\bigr)}{\sqrt{p_{(i)}(1 - p_{(i)})}}, \qquad p_i = 1 - \Phi(X_i),
$$

with threshold $\sqrt{2(1+\delta)\log\log n}$ for any $\delta > 0$ and fixed $0 < \alpha_0 < 1$, has both error probabilities tending to zero, without knowledge of $(\beta, r)$.

## Expansion

The node needs: the lower bound, via the likelihood ratio $L_n = \prod_i(1 - \varepsilon_n + \varepsilon_n e^{\mu_n X_i - \mu_n^2/2})$, a truncated second-moment argument showing $L_n \to 1$ in probability under $H_0$ below the boundary; the null behaviour of $\mathrm{HC}_n^\ast$, which is the normalized uniform empirical process maximum and grows like $\sqrt{2\log\log n}$ by the Darling–Erdős / Jaeschke theorem; and the alternative behaviour, showing that at the threshold $t = \sqrt{2q\log n}$ with optimally chosen $q$ the standardized excess count diverges polynomially above the boundary.

## Depends on

- [The Bonferroni procedure controls the FWER](../../hypothesis-testing/multiple-testing/bonferroni-correction/measure-bonferroni-familywise-error-le.md)

## Proof depends on

- [The Bonferroni procedure controls the FWER](../../hypothesis-testing/multiple-testing/bonferroni-correction/measure-bonferroni-familywise-error-le.md)

## Sources

- D. Donoho and J. Jin, "Higher criticism for detecting sparse heterogeneous mixtures", *The Annals of Statistics*, 2004, Sections 1 and 3, <https://doi.org/10.1214/009053604000000265>.
