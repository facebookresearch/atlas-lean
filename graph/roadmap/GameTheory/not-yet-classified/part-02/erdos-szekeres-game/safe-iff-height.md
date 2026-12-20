# Safety test by two subsequence lengths

Given a natural target $a$, a finite rational history $h$ stored newest first, and a candidate
$x$, let $u,d$ count the maximum numbers of previous entries in an increasing or decreasing
subsequence, respectively, to which $x$ can be appended. The move is safe for increasing target
$a$ and decreasing target three exactly when $x$ is fresh, $u\lt a-1$ and $d<2$. The subtraction
is truncated on natural numbers, so no move passes the test when $a=0$ or $a=1$.

## Sources

- Lara Pudwell, [arXiv:2411.17875v5](https://arxiv.org/html/2411.17875v5), 5 March 2026, §§1–2 (avoidance and ending lengths). This criterion tests an actual candidate rational.
