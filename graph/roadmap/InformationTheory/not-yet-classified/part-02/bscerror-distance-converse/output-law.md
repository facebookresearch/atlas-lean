# Conditional BSC output law

Given a binary input word $x$ of length $n$ and a crossover
parameter $p\in[0,1]$, the output coordinates are independent. At position $i$, the output is
$x_i$ with probability $1-p$ and its opposite with probability $p$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.2, binary symmetric channel, p. 117, and §6.5, Exercise 6.5, p. 129. The exercise asks about communication over the BSC. This definition realizes the independent flips as a finite product measure.
