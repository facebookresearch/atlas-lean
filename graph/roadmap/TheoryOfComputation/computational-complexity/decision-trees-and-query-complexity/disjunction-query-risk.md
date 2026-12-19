# Minimum prediction error for disjunction with a query budget

Take $n$ independent Boolean inputs, each true with probability $p\in[0,1]$, and allow at
most $d\le n$ distinct bit queries on every input. Over deterministic adaptive trees, the
least probability of incorrectly predicting whether any bit is true is
$\min\{(1-p)^n,(1-p)^d-(1-p)^n\}$. It is attained by scanning $d$ prescribed bits and
choosing the better constant answer if all are false. Repeating a query gives no extra
information. In particular a predictor confined to $d$ fixed coordinates cannot do better.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Example 10.45, p. 305, describes failure of approximation by small juntas for OR at its critical bias; Example 8.65, p. 231, states the optimal exact evaluation cost. The finite minimum prediction error for bounded adaptive queries at each bias, including endpoints, is proved here.
