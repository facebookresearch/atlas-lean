# Sylvester–Schur criterion from the Erdős layer bound

Let $n < k$ be natural numbers, put $N = k + n - 1$ and $L = \lfloor \log_2 N \rfloor$
(with $L = 0$ when $N = 0$), and write $m\#$ for the product of the primes at most $m$.
Set $P_0 = n\#$ and $P_j = \lfloor N^{1/(j+1)} \rfloor\#$ for $j > 0$. If

$$
n! \cdot \prod_{0 \le j < L} P_j < k^n,
$$

then some prime $p > n$ divides $\binom{N}{n}$. The product is $1$ when $L = 0$.
When $n = 0$, the bound cannot hold: each factor is positive, and $k^0 = 1$.
