# KL divergence is locally chi-square

On a finite alphabet set $R_t=(1-t)Q+tP$.
In nats, $D(R_t\Vert Q)/t^2$ tends from the right at zero to half of Pearson's chi-square
divergence. Under support inclusion this is the finite sum of $(P(x)-Q(x))^2/(2Q(x))$,
with shared zeros contributing zero. Without support inclusion the divergence is infinite
for each positive mixing weight up to one, and the limit is infinite as well.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §2.6.1, Proposition 2.21, (2.30), pp. 37–38, gives the scaled KL liminf; its proof gives the limit for finite chi-square divergence. This finite-alphabet proof uses nats and also shows that a support violation makes KL infinite at every mixing weight in $(0,1]$. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
