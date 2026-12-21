# Two independent preprocessing runs restore constant success

Concatenate the two
materialized lists (hence $2L$ slots). If the probability of missing the fixed target is at
most $b$ in one run, it is at most $b^2$ in the concatenation. In particular $a\le1/3$ and
$m(8/9)^h\le1/6$ above give failure at most $1/4$, better than the required $1/3$. Duplicate
entries do not affect the event, and no independence inside a list is assumed.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Definition 7.54, pp. 254–255, requires first-stage success at least $2/3$. This independent repetition offsets loss due to coefficient recovery in Problem 7.12(3).
