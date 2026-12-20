# Exact split probability for two roots

Suppose the finite field $F$ has odd size
$q=2h+1$ and decidable equality. If $x\ne y$ are roots of $g\in F[X]$, exactly $2h(h+1)$
pairs $(a,b)\in F^\times\times F$ produce a splitting factor with exactly one of the
affine images $ax+b,ay+b$ as a root. Thus uniform independent choices of $a,b$ separate
the pair with probability $(q+1)/(2q)$, greater than one half.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, Appendix D, §D.7, Proposition D.7.7(2)–(3) and Algorithm D.7.2, pp. 539–540, use a random nonzero slope and a shift over an odd finite field; the proof gives $(q+1)/(2q)$; the exact count of separating transformations is proved here.
