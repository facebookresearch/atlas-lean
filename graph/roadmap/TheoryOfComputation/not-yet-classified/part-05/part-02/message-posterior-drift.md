# A message cannot appreciably bias many independent coordinates

Suppose $n$ independent coordinates have respective probability masses $p_i$ on one
finite alphabet. A message takes values in a finite set with probabilities
$m_b$. For each positive-probability message let $q_b$ be the conditional law of the
whole word, so mixing these laws gives the original product law. Let $D_{bi}$ be total
variation (half the sum of absolute differences) between coordinate $i$'s posterior and
its original law. Then $2\sum_i D_{bi}^2\le-\log m_b$ whenever $m_b>0$, and
$2\sum_b m_b\sum_i D_{bi}^2\le-\sum_b m_b\log m_b$. Logs are natural and zero-mass
messages contribute zero.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
