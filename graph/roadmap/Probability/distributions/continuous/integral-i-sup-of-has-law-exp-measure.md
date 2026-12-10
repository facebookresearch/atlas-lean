# Expected maximum of independent exponential random variables

Let $m \ge 1$ and
let $X_1, \dots, X_m$ be independent random variables with the exponential law of a common rate
$r > 0$. Then

$$\mathbb E\big[\max(X_1, \dots, X_m)\big] = \frac1r \sum_{k=1}^{m} \frac1k.$$

## Sources

- B. A. Alpay and M. M. Desai, *Effects of selection stringency on the outcomes of directed evolution*, PLoS ONE 19 (2024) e0311438 (the published version, read on PubMed Central, PMC11472920), Results, "Diversification can help explore heterogeneous DFEs", state the formula. The proof is derived here: by independence $P(\max_i X_i \le t) = (1 - e^{-r t})^m$ for $t \ge 0$, and the layer-cake formula gives $\mathbb E[\max_i X_i] = \int_0^\infty \big(1 - (1 - e^{-r t})^m\big) \, dt$, which equals $\frac1r \sum_{k=1}^m \frac1k$.
