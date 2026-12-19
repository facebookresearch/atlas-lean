# Comparing two prefixes of the same list

For a list $l$ and natural numbers $m,n$, the first $m$ entries of $l$ form a prefix of its first $n$ entries exactly when $m\le n$ or the length of $l$ is at most $n$.

## Idea

If $m>n$, the first $m$ entries can be a prefix of the first $n$ only when $n$ already reaches the end, so both prefixes are the whole list.

## Statements

- [Comparing two prefixes of the same list (`List.take_isPrefix_take`)](comparing-two-prefixes-of-the-same-list.md).
