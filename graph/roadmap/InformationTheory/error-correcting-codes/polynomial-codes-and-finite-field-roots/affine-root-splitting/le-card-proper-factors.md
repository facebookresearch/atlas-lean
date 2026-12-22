# Success count for the proper-factor step

Let a polynomial $g$ have distinct roots $x,y$
in a finite field of size $2h+1$ with decidable equality. Choose a nonzero slope $a$ and any
shift $b$. At least $2h(h+1)$ choices give a nonunit greatest common divisor of the transformed
polynomial $g((X-b)/a)$ and $X^h-1$ that is not divisible by the entire transformed polynomial.
Thus this factor is proper even if $g$ has further roots or repeated factors.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, Appendix D, §D.7, Proposition D.7.7(2)–(3) and Algorithm D.7.2, pp. 539–540, use a random nonzero slope and a shift over an odd finite field; the lower bound on transformations producing a proper gcd, also with repeated roots elsewhere, is proved here.
