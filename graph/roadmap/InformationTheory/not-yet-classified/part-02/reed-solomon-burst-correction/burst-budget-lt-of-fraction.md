# Finite burst budget at a prescribed rate

Let $n,m>0$, $k\le n$ and $\varepsilon\ge0$.
Suppose the nominal covered fraction $st/(nm)$ is at most $(1-k/n-\varepsilon)/2$ and
$2m\le\varepsilon t$. Then $2s(1+\lceil\max\{t-1,0\}/m\rceil)\lt n-k+1$: even counting the extra
blocks at window boundaries, twice the symbol-error budget stays below the Reed–Solomon
distance $n-k+1$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction problem. This finite formulation and its conventions are used here, rather than asserted in the exercise.
