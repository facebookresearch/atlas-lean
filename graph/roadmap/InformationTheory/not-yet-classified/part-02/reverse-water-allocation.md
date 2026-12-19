# Reverse water-filling minimizes the parallel Gaussian source rate functional

Let $v_i>0$ be finitely many component variances and let $0\lt D\le\sum_i v_i$ be a total
distortion budget. A positive level $t$ exists with $\sum_i\min(v_i,t)=D$. Among positive
distortion allocations of total at most $D$, clipping each variance at $t$ minimizes the
sum of scalar rates $\frac12\sum_i\max(0,\log(v_i/d_i))$ in nats. The minimizing allocation
is unique; allocating more than the variance to any component cannot improve it.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part V, Exercise V.21(b), displayed parallel Gaussian reverse-water allocation, p. 550. The exercise asks for Gaussian rate–distortion in terms of clipped eigenvalues. The separate finite optimization in nats over positive distortion allocations, existence of a level and uniqueness of the allocation are proved here, not the operational coding theorem. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
