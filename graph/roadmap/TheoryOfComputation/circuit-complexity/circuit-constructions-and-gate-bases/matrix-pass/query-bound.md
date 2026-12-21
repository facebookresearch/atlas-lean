# The clock captures every halting bit of the implicit description

For a word of length $l$ and $q$ control states, the local query costs at most
$l+1+q(l+1)(w+1)2^{w+1}$. If it halts, the result is unchanged by installing that clock.
The factors count control, the read head, the work head and the full binary work tape.

## Sources

- Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7, p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source specifies circuits by querying their descriptions. The finite-configuration clock is proved here.
