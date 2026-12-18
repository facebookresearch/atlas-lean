# Finite random-coding bound with a decoding radius

Fix a length $n>0$, $M$ message
labels and a BSC crossover $0\le p\lt r\le1/2$. A binary table with $M$ labels and a decoder of
radius $\lfloor rn\rfloor$ has maximal error at most twice the sum of the displayed noise-tail
and collision bounds. The channel independently flips each bit with probability $p$; $h(r)$
is binary entropy in nats. The factor two outside the sum comes from retaining half the labels.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.3, p. 129. The exercise asks for an asymptotic exponent. Here the proof bounds finite maximal error using a noise tail and a random-code collision term, with the outer factor two from expurgation; h in this estimate is entropy in nats.
