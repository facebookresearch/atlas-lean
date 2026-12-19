# L² weak law of large numbers

Let $X_1, X_2, \dots$ be real random variables on a [probability space](../../foundations/probability-measures/is-probability-measure.md) with $EX_i^2 < \infty$ that are uncorrelated, meaning
$E(X_i X_j) = EX_i \, EX_j$ whenever $i \ne j$, with [expected value](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) $EX_i = \mu$ and $\operatorname{var}(X_i) \le C < \infty$ for all $i$.
Let $S_n = X_1 + \dots + X_n$. Then $S_n / n \to \mu$ in $L^2$, that is, $E(S_n / n - \mu)^2 \to 0$, and in
probability, as $n \to \infty$.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed., Section 2.2.1 (uncorrelated random variables) and Theorem 2.2.3, p. 57 (page numbers of the author's January 2019 PDF).
