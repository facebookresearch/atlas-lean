# Delsarte's linear programming bound

For natural $n,d$, let $A(n,d)$ be the greatest
size of a binary length-$n$ code with distinct words at Hamming distance at least $d$. With
$K_k$ the binary length-$n$ Krawtchouk polynomials, maximize $\sum_{i=0}^n a_i$ over nonnegative
real $a_i$ with $a_0=1$, $a_i=0$ for $0\lt i\lt d$, and $\sum_{i=0}^n a_iK_k(i)\ge0$ for each
$0\le k\le n$. The maximum exists and bounds $A(n,d)$ from above. In particular, for real
coefficients $b_0>0$ and $b_k\ge0$ for $1\le k\le n$, put $f(i)=\sum_{k=0}^n b_kK_k(i)$.
If $f(i)\le0$ at each integer $d\le i\le n$, then $A(n,d)\le f(0)/b_0$.

## Sources

- R. J. McEliece, E. R. Rodemich, H. Rumsey and L. R. Welch, [*New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities*](https://doi.org/10.1109/TIT.1977.1055688), IEEE Transactions on Information Theory 23(2) (1977), §II, (2.2)–(2.4), p. 159, and §III, Theorem 1, p. 161.
