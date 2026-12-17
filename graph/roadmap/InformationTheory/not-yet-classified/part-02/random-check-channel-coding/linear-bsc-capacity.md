# All rates strictly below BSC capacity are achievable by linear codes

Fix iid bit
flips with crossover $0\le p<1/2$ and a target binary rate $0\le R<1-h_b(p)/\ln2$, where
$h_b$ is entropy in nats. Some fixed radius fraction $p\lt r<1/2$, exponent $a>0$, and cutoff
$N$ work for every length $n\ge N$: a check matrix has kernel dimension at least $Rn$, and
the syndrome decoder using the ball of radius $\lfloor rn\rfloor$ has error at most
$2\exp(-an)$ for every word of that kernel. No message expurgation or efficient search is assumed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.4, p. 129, asks for existence of capacity-achieving linear codes. Here every strictly subcapacity rate is obtained at all sufficiently large lengths with a uniform messagewise exponential error bound; no efficient search is established.
