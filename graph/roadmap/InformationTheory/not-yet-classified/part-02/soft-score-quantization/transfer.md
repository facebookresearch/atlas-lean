# Score transfer with a strict real margin

For a finite alphabet $A$, let $w$ be nonnegative with norm $W>0$, $k\ge2$, $\varepsilon>0$, and a
positive integer scale $B$ satisfying $n\le\varepsilon B$. If a word's score exceeds
$(1+\varepsilon)\sqrt{k-1}\,W$, its rounded integer score squared strictly exceeds $k-1$ times the
sum of squares of the rounded table. All scores are nonnegative, so this is the strict
integer-oracle threshold with the square root removed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.13(1)–(2), p. 269; the integer and slackened real list problems are posed for polynomial evaluations; here k≥2, W>0 and εB≥n suffice for the strict real margin on any word to imply the squared integer threshold.
