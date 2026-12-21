# Probability of passing every parity check

Fix a word $x$ of length $n$ and Hamming
weight $w$ over the binary field. With $m$ independent rows and independent Bernoulli entries
of parameter $p\in[0,1]$, the probability of syndrome zero is $((1+(1-2p)^w)/2)^m$. This is
a finite sum of the actual PMF over the event, using real masses.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.7, Exercise 11.15(2), pp. 230–231, asks for the mean weight spectrum. Here the zero-syndrome probability is derived separately for each fixed word at arbitrary Bernoulli bias.
