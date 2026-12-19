# Block averages retain the sign of a geometric autocorrelation

Let $M=n+1$, $0<|r|<1$ and $v>0$. For a stationary signal with covariance $v r^{|k|}$ at lag $k$,
the covariance of averages of disjoint blocks of $M$ observations at block lag $h+1$ is the double
sum $C_h=\frac{v}{M^2}\sum_{i,j\lt M} r^{(h+1)M+j-i}$, and the variance of a block average plus
independent noise of variance $e$ is $V=\frac{v}{M^2}\sum_{i,j\lt M} r^{|i-j|}+e$; the theorem takes
these sums as given. With $G=\sum_{i\lt M} r^i$, every positive block lag has the closed form
$C_h=\frac{v}{M^2}\,r\,G^2\,(r^M)^h$; in particular $C_0\ne0$ has the sign of $r$, even when $M$
is even. The readings $V$, $C_0$, $C_1$ recover $r$ as $|C_1/C_0|^{1/M}$ with the sign of $C_0$,
then $v=C_0M^2/(rG^2)$ and $e=V-\frac{v}{M^2}\sum_{i,j\lt M} r^{|i-j|}$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, p. 233 (stationary processes described by an autocovariance function). Proved here: the closed form of the rectangular-block covariances and the three-reading inverse. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
