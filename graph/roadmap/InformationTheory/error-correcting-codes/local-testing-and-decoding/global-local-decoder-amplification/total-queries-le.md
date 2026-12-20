# Query budget for a complete run

Fix a finite set of coordinates $I$, $t$ trials,
a seed tuple $U$, and a query cost for each coordinate and seed. If every call uses at most
$q$ queries, their total is at most $|I|tq$, counting calls at different coordinates separately.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §13.1, proof of Theorem 13.1.6, p. 277. The source estimates the runtime of repeated local interpolation and final interpolation. Here the separate finite query charges sum to at most |I|tq; no interpolation time is counted.
