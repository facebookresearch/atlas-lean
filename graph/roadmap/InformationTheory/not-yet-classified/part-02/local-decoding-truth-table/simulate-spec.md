# Exact simulation on each branch

For any adaptive tree $T$ and deterministic procedure
$A$, write $w$ for its answer table and $L$ for the query trace. The simulated bit equals the
oracle evaluation on $w$. There are $|L|$ calls, at most the depth of $T$, and the total charge
is $1+|L|+\sum_{i\in L}\operatorname{cost}(A(i))$, summing with multiplicity.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.4, Lemma 24.4.6, pp. 473–474. The source argues that local decoding remains polynomial-time after query substitution. The exact branch charge, counting repeated calls and visited nodes, is proved here.
