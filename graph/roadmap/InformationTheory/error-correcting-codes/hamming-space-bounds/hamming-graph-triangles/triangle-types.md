# Triangle mismatch patterns

For three words $u,v,w$ of length $n$, record at each position the pair of bits indicating
whether $v$ and $w$ differ from $u$. A type is a multiset of $n$ such pairs. Retain those for
which the counts of first bits set, unequal bits, and second bits set all lie strictly between
zero and $d$. These are precisely the admissible types at strict graph threshold $d$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.10(2), pp. 90–91 (finite type refinement).
