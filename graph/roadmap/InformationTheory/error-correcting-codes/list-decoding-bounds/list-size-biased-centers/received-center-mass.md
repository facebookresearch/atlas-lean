# Point masses and the uniform-center mean list size

For a nonempty code $C$ of $M$ length-$n$ words over a finite alphabet of size $q$ with decidable
equality, let $r$ be a natural radius. Write $L(y)$ for the number of codewords at Hamming
distance at most $r$ from $y$, and $V$ for the common radius-$r$ ball volume. Then the sum of
$L(y)$ over all $q^n$ words is $MV$, so the mean under uniform centers is $MV/q^n$. Under
uniform codeword transmission followed by a uniform choice from that ball, the point mass at
$y$ is instead $L(y)/(MV)$. In the volume formula the natural difference $q-1$ is clipped at
zero; this also covers the empty alphabet at length zero.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §23.7, Exercise 23.15(1)–(5), p. 449, asks for ball degrees, their uniform-center mean, and sampling a uniform edge at radius $(1-\varepsilon)d$. Here those counts give the exact received-word PMF $L(y)/(MV)$ at any natural radius.
