# Binary symmetric channel on one block

For sent and received binary words $x,y$ of
length $m$, multiply one factor per bit: $1-p$ at a match and $p$ at a flip. For $0 \le p \le 1$
this is the probability of receiving $y$ from $x$ under independent flips of probability $p$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §15.2, p. 306, uses independent BSC flips to justify independence across blocks. Here the finite product of match and flip factors defines the probability of a particular received block for every p∈[0,1].
