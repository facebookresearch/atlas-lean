# Expected kernel weight spectrum

For a binary $m\times n$ check matrix sampled with
i.i.d. entries of parameter $0\le p\le1$, the expected number of kernel words of natural weight
$w$ is $\binom nw((1+(1-2p)^w)/2)^m$. The zero word counts at $w=0$, and $w>n$ gives zero.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.7, Exercise 11.15(2), pp. 230–231, asks for this expectation for weights through $n$ in the sparse setting. Here it is proved for arbitrary $m,n$, all $p\in[0,1]$, and every natural weight, with zero count above $n$.
