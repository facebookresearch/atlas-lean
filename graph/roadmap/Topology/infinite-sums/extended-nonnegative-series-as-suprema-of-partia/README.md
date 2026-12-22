# Extended nonnegative series as suprema of partial sums

Let $f:\mathbb N\to[0,\infty]$ be a sequence of extended nonnegative real numbers. Its infinite sum equals the supremum over $n\in\mathbb N$ of its initial partial sums $\sum_{i<n}f(i)$. The partial sum at $n=0$ is zero, and the supremum may be infinite.

## Idea

Every finite set of natural-number indices fits in some initial interval. Since the terms are nonnegative, extending that set to the interval cannot decrease its sum.

## Statements

- [The supremum of initial partial sums (`ENNReal.tsum_eq_iSup_nat`)](the-supremum-of-initial-partial-sums.md)
