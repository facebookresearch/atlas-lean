# Power saving for actual Hamming-graph triangles

At every sufficiently large binary length $n$, set $N=2^n$. Join distinct words at distance
strictly below $\lfloor n/5\rfloor$, and write $\Delta$ for the graph's maximum degree. Its
number of unordered triangles is at most $10^{19} N\Delta^{39/20}$, so one may take
$\eta=1/20$ in the saving over $N\Delta^2$. No independent-set or coding bound is claimed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.10(3), pp. 90–91 asks for some $\eta>0$ in an asymptotic triangle bound. Here the proof gives $\eta=1/20$ and prefactor $10^{19}$ for unordered triangles with the floored strict cutoff.
