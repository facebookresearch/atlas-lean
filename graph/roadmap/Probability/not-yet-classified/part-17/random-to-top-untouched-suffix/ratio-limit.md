# Window likelihood on a fixed suffix

For $n$ labels and $t$ independent uniform requests,
let $M$ be the number of labels never requested and $R_t(s)=\sum_{m=0}^{s}m!\Pr(M=m)$. Suppose
$t(n)/n-\log n\to c$ and put $\lambda=e^{-c}$. For every $s\ge0$,
$R_{t(n)}(s)\to e^{-\lambda}\sum_{m=0}^{s}\lambda^m$ as $n\to\infty$.

## Sources

- derived here from the untouched-count law.
