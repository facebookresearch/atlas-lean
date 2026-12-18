# Existence of a code meeting both distance targets

Fix a $q$-element field with decidable equality, natural $0\le k\le n$ with $n>0$, and
positive distances $d,e$. Write $x^- = \max\{x-1,0\}$, $h=\max\{n-k,0\}$ and
$V_j=\sum_{i\lt j}\binom ni(q^-)^i$. Put $B=(V_d)^-(q^k)^-+(V_e)^-(q^h)^-$. If $B<(q^n)^-$, there
exists a $k$-dimensional code with minimum distance at least $d$ whose orthogonal dual has
minimum distance at least $e$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.4, p. 88, asks about random primal and dual GV distances. Here the strict numerical criterion $B<q^n-1$ proves finite existence for chosen distance targets, not a separate asymptotic rate theorem.
