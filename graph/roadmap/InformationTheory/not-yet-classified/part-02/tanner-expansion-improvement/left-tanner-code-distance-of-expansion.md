# Strengthened distance bound from vertex expansion

Let $F$ be a field with decidable equality and let $L,R$ be finite sets of left vertices and
checks, with decidable equality on $L$. At each check $v$, $d$ ordered ports name distinct
left vertices; each left vertex occurs on $c>0$ ports overall. The inner linear code $D$ of
length $d$ has minimum Hamming distance at least the positive integer $\Delta$. Write $C$ for
the left-vertex Tanner code imposing $D$ at every check. Suppose $B\ge0$ is a real cutoff and
$\alpha>c/\Delta$: every nonempty set $S\subseteq L$ of size at most $B$ touches at least
$\alpha|S|$ distinct checks. Every nonzero $x\in C$ has weight strictly larger than $B$ and at
least $\alpha\Delta\lfloor B\rfloor/c$. Consequently $d(C)$ is at least the ceiling of the
second bound, with infinite distance allowed for the zero code.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.4, Theorem 11.4.4, pp. 216–217, proves the binary bound >γn. Section 11.7, Exercise 11.13(1), p. 230, asks for the strict improvement >αγnΔ/c. Here the finite arbitrary-field bound is >B and ≥αΔ⌊B⌋/c, not a strict improvement at the second threshold.
