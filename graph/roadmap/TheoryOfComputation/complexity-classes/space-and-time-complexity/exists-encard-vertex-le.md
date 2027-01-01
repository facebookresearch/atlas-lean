# Number of configurations within a space bound

Fix $k\in\mathbb N$, a finite set of tape symbols and a finite set of running states. There
is a constant $c\in\mathbb N$ such that for all $n,s\in\mathbb N$ with
$s\ge\lceil\log_2(\max\{n,1\})\rceil$, the number of
[vertices](vertex.md) for $k$ work tapes, input length $n$ and budget $s$ is at most

$$
2^{c\max\{s,1\}}.
$$

The bound counts all configurations admitting one interval per work tape that covers cell
$0$, the head and every non-blank cell, with at most $s$ cells across the intervals. It
includes unreachable configurations. At $n=0$ or $n=1$ the lower bound on $s$ is zero.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Section 4.1, Claim 4.4 (not read; unverified).
  Claim 4.4 bounds the number of reachable configurations by $2^{cS(n)}$ for space bound
  $S$. The bound $2^{c\max\{s,1\}}$ for all configurations using at most $s$ work-tape
  cells, including the case $s=0$, is derived here.
