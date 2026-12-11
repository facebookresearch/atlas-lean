# Generalized Singleton bound for list decoding

A finite code $C$ of length $n$ over a
nonempty alphabet of size $q$, list decodable from $e$ errors with list size $L \ge 1$,
satisfies $|C| \le L q^{n - a}$ for $a = \lfloor (L + 1)e/L \rfloor \le n$. For a linear code
over a field of size $q > L$, its dimension is at most $n - a$.

For $e = \lfloor \rho n \rfloor$ with $\rho \ge 0$, positive length $n$, nonempty $C$ and
$q \ge 2$, the rate $R = \log_q |C| / n$ satisfies the explicit finite-length bound

$$\rho \le \frac{L}{L + 1}(1 - R) + \frac{\frac{L}{L + 1}(\log_q L + 1) + 1}{n}.$$

For fixed $q$ and $L$, the final term tends to zero, giving the asymptotic bound.
The case $L = 1$ recovers the Singleton bound. The assumptions that the alphabet is nonempty
and that $\rho \ge 0$ are kept from the source's setting; the bounds hold without them.

## Proof sketch

Suppose $|C| > L q^{n-a}$. By pigeonhole some $L + 1$ distinct codewords $c_1, \dots, c_{L+1}$ agree on the first $n - a$ coordinates. Split the last $a$ coordinates into blocks $I_1, \dots, I_{L+1}$ of sizes $\lfloor a/(L+1) \rfloor$ or $\lceil a/(L+1) \rceil$, and let $y$ agree with the common value on the first $n - a$ coordinates and with $c_j$ on its own block $I_j$. Then $c_j$ can differ from $y$ only on the other blocks, so $\mathrm{wt}(c_j - y) \le a - |I_j| \le a - \lfloor a/(L+1) \rfloor \le e$, and the ball of radius $e$ around $y$ contains $L + 1$ codewords. For a linear code, $q^k \le L q^{n-a} < q^{\,n-a+1}$ when $q > L$, and since $k$ is an integer this gives $k \le n - a$.

## Expansion

Statement prerequisites:

- [List-decodable code](../list-decoding/is-list-decodable.md)
- [Singleton bound](../bounds-on-code-size/singleton-bound.md)

## Sources

- Chong Shangguan and Itzhak Tamo, "Combinatorial list-decoding of Reed-Solomon codes beyond the Johnson radius", STOC 2020, arXiv:1911.01502, Theorem 1.2, equations (1) and (2), for the size and dimension bounds. The source does not prove the finite-length rate bound.
