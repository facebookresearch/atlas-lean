# An exponential list at the zero center with separated codewords

Let a finite alphabet
have size $q\ge2$ and a zero symbol. Fix $0\lt \rho\le1$ and $0\lt \varepsilon\lt \min(4\rho,\theta)$,
where $\theta=2\rho-q\rho^2/(q-1)$. At every sufficiently large length $n$ there is a code of
size at least $\exp(\varepsilon^2 n/16)$, all of weight at most $\rho n$, with pairwise distance
at least $(\theta-\varepsilon)n$. Hence the list at zero is the entire code and the normalized
base-$q$ rate is at least $\varepsilon^2/(16\ln q)$. No equality case at the limiting distance,
linear structure or decoding algorithm is asserted.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.9(1)–(3), pp. 153–154, asks for an asymptotic rate and its Johnson-radius interpretation. Here a strict distance gap gives an explicit base-$q$ rate $\varepsilon^2/(16\ln q)$ with all words in one ball, including the stated $\rho=1$ endpoint; the conclusion is not parametrized by the inverse Johnson bound.
