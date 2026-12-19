# Filtered integer-oracle list

Given an encoding $E$ of candidate messages, an admissibility test, a real table $w$, and an
integer oracle returning a finite set, call it on the converted table. Keep precisely those
returned admissible messages whose original score exceeds $(1+\varepsilon)\sqrt{k-1}\,W$, for
$k\ge1$ and $W$ the norm of $w$. This uses exact real comparisons, not a bit-cost model.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.13(1)–(2), p. 269; the integer and slackened real list problems are posed for polynomial evaluations; here the proposed filter checks admissibility and the original strict real score on every returned candidate using exact comparisons.
