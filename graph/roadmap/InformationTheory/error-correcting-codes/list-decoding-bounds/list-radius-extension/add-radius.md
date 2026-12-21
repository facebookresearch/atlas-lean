# List size after enlarging a Hamming ball

Let $C$ be a finite code of length $n$ over a
finite alphabet of $q$ symbols with decidable equality. If every radius-$e$ ball meets $C$ in
at most $L$ words, then every radius-$(e+s)$ ball meets it in at most $L V_q(n,s)$ words,
where $V_q(n,s)=\sum_{j=0}^s\binom nj\max\{q-1,0\}^j$. All radii and budgets are natural
numbers; no minimum distance or linearity hypothesis is needed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.2, p. 151. The exercise asks for a polynomial list budget starting from unique decoding. Here any starting cap L gives the sharper finite bound L times the entire radius-s Hamming-ball volume.
