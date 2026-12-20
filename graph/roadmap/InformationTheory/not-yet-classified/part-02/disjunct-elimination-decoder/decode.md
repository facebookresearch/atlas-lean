# Elimination with a consistency check

Given a Boolean $t$-by-$N$ test table and $t$
observed bits, remove every item used by a negative test. Store the surviving flags before
checking the predicted outcomes: a row is positive exactly when it contains a surviving
item. Return the surviving set if these predictions match all observations, and no set
otherwise. The second output counts matrix entries inspected by the two complete scans.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §22.3.1, Lemma 22.3.5 and Algorithm 22.3.2, pp. 419–420, give negative-test elimination and final consistency checking with $O(tN)$ time on disjunct matrices. Two full scans and the accompanying exact probe counter belong to this implementation.
