# When should a two-phase control estimate buy unpaired cheap readings?

A paired unit supplies an expensive response and its cheap predictor. All cheap readings,
including the paired ones, enter the pooled predictor mean. Write $q\ge1$ for the ratio
of all to paired readings, and let the two costs be $a^2$ per expensive response and $b^2$
per cheap reading. In standard-deviation units the response has residual part $s$ and predictable
part $c$, and the predictor has scale $v$; here $a$, $b$, $s$, $c$ and $v$ are all positive. In the
continuous allocation problem,
additional cheap readings improve the best cost-scaled variance exactly when $ac>bs$.
Then $q=ac/(bs)$ and the unique control coefficient is $c/v$. Otherwise $q=1$ is uniquely
optimal and the coefficient is immaterial, since the two predictor means coincide.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Exercise VI.3, p. 660 (linear estimation with quadratic risk). Proved here: the optimal nested two-phase design and the threshold for unpaired readings. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
