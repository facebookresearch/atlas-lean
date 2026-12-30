# Johnson rate bound

For a real number $\delta$, the number $1-H(J(\delta))$, where $H$ is
the binary entropy in bits and $J(\delta)=\frac12\bigl(1-\sqrt{1-2\delta}\bigr)$ is the binary
Johnson radius, with the square root read as $0$ for $\delta>1/2$, so that $J(\delta)=1/2$ and the
number is $0$ there. For a relative distance $0\le\delta\le1/2$, this is the asymptotic
Elias–Bassalygo bound on the rate of binary codes of relative distance $\delta$, and it is the least
of the numbers $1-H(\rho)$ over the radii $0\le\rho\le J(\delta)$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, with $q=2$: §7.3, Theorem 7.3.1, p. 140, for the radius, and §8.1, Theorem 8.1.1, p. 161, for the rate. The description as a least value is derived here.
