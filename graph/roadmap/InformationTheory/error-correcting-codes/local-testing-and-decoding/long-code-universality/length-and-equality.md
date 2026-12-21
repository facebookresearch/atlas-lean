# Maximum repeat-free length and its equality case

Suppose $M,I,A$ are finite, and
every two different coordinates of $E:M\to A^I$ have different response functions on $M$.
Writing $m=|M|$ and $q=|A|$, its length is at most $q^m$. Equality holds precisely when a
bijection on coordinate labels identifies $E$ with the full evaluation table $(f(x))_f$,
where $f$ ranges over every function from $M$ to $A$. In particular the binary long code on
$2^k$ labels uses $2^{2^k}$ coordinates; up to reindexing it is the only extremizer for those
fixed message labels.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §2.7, Exercise 2.35, p. 51 asks for maximal length for the binary long code. Here the bound is $q^m$ for $m$ finite labels and $q$ symbols; equality is characterized up to coordinate reindexing.
