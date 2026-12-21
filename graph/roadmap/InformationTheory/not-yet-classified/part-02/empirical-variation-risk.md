# A finite-sample total-variation risk bound for categorical frequencies

Take $n>0$ independent draws from a probability vector $p$ on $k>0$ categories, allowing
zero masses. The expected total variation between the empirical frequencies and $p$ is at
most $\sum_i\sqrt{p_i(1-p_i)}/(2\sqrt n)$, hence at most
$\min\{1,\sqrt{(k-1)/n}/2\}$. Total variation means half the sum of absolute coordinate
errors; the expectation here uses the actual multinomial count law.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part VI, Exercise VI.8(b), (VI.15), p. 664, asks for the empirical-law upper bound up to constants when $k\ge2$. The distribution-dependent finite bound, its explicit constant and the one-category case are proved here; no minimax lower bound is asserted. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
