# Hellinger separation bounds the precision of a two-law estimator

For laws $p,q$ on a finite alphabet and a real statistic, let $m_p,m_q$ be its means,
$V_p,V_q$ its variances, and $h=\sum_x(\sqrt{p_x}-\sqrt{q_x})^2$. The squared mean shift
is at most $h[2(V_p+V_q)+(m_p-m_q)^2]$. In particular, for $h>0$ the average variance is
at least $(m_p-m_q)^2(1/h-1)/4$. For an unbiased estimator the shift is the difference of
the respective target values. Neither distribution needs to dominate the other.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part VI, Exercise VI.5(a), (VI.4), p. 661. The exercise asks for the two-parameter variance bound for an unbiased estimator. The finite-law formulation for an arbitrary statistic, with the difference of its actual means and the undivided inequality at zero separation, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
