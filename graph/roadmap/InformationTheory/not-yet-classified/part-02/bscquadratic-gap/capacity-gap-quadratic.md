# Quadratic reliability in the gap below BSC capacity

Fix $0\lt p<1/2$. There exist
constants $c,a,\varepsilon_0>0$ depending only on $p$. For every $0\lt \varepsilon\le\varepsilon_0$
and every sufficiently large $n$ (the cutoff may depend on the gap), an injective encoding of
rate at least $1-h(p)/\ln2-\varepsilon$ has error at most $\exp(-c\varepsilon^2 n)$ on **every**
message under iid bit flips. The decoder radius is $\lfloor(p+a\varepsilon)n\rfloor$; rate is
measured in bits per use and $h$ in nats. This is an achievable exponent, not a matching converse.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.3, p. 129. The exercise asks for achievability with a quadratic gap exponent for 0≤p<1/2 and small gaps. Here for fixed 0<p<1/2, bit rate at least 1−h(p)/ln 2−ε and a rounded radius give error at most exp(−cε²n) on each message for sufficiently large n, not a sharp converse exponent.
