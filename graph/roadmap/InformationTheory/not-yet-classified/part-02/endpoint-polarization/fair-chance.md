# Fair binary terminal probability

Given a history $w$, a natural number $m$, and an event
$E$ on binary histories, draw $m$ independent fair bits, prepending each new bit to the history.
The result is the probability that $E$ holds at the end. Each extension has mass $2^{-m}$; at
$m=0$ the result is the indicator of $E(w)$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.5.3, Lemma 16.5.16, pp. 337–338 (finite fair-tree model).
