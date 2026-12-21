# Exact Gaussian decoding error of an orthogonal pulse

Among $k+1$ coordinates, one receives a pulse of real amplitude $a$ and the other $k$ receive
zero. All noises are independent centered Gaussians with common variance $v>0$. The chance
that the pulsed coordinate is largest equals $E[\Phi((a+Z)/\sqrt v)^k]$, where $Z$ has the
same noise law and $\Phi$ is the standard Gaussian distribution function. Strict and weak
comparisons give the same success. The error is at most the expectation of the smaller of one
and $k(1-\Phi((a+Z)/\sqrt v))$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §21.1, (21.4)–(21.6), p. 413, gives the positive-pulse decoding formula with $M-1$ competitors and an error bound using $M$ times a Gaussian tail. This formalization treats the largest-coordinate event for any real amplitude, accounts for ties, and proves the bound using the actual number of competitors. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
