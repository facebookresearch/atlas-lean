# Choosing the alphabet exponent for an arbitrary distance gap

Fix $0\lt \varepsilon\le1$
 and put $m=\lceil1/\varepsilon\rceil$. Then $m>0$, $1/m\le\varepsilon$ and
 $1/(2m)\ge\varepsilon/4$. The field size $2^{4m}$ is at most $2^{8/\varepsilon}$. Thus the
 reciprocal-gap parameters allow relative distance greater than $1-\varepsilon$ while using a
 message rate of at least $\varepsilon/4$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.7, Exercise 11.16, p. 232. The exercise specifies asymptotic orders. Here the choice m=⌈1/ε⌉ for 0<ε≤1 gives the finite constants ε/4 for the rate lower bound and 2^(8/ε) for the sufficient alphabet-size upper bound.
