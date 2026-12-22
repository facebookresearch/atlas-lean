# Parameters of the conditionally constructed linear code

Fix a finite field of $q$
 elements with decidable equality, and natural $k,n,d$ with $d>0$. Write $a=\max\{q-1,0\}$
 and $u=\max\{q^k-1,0\}$. Suppose $u\sum_{0\le j\lt d}\binom{n}{j}a^j\lt q^n$. Build $n$ columns
 by minimizing at each stage the total number of low-weight suffixes for the nonzero messages.
 The binary or nonbinary code spanned by the rows has dimension $k$ and Hamming distance at
 least $d$. The zero code is assigned infinite minimum distance.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Algorithm 4.5.1 and Exercise 4.8(1)–(4), pp. 89–90. Part (4) asks for distance and parameters of the constructed GV code. Here a finite strict inequality using q^k−1 nonzero messages and the ball of weight below d gives full dimension k and distance at least d, including the stated zero-code convention.
