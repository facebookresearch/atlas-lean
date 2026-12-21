# Error under enumeration of all seeds

Let $P$ be a law on a finite input alphabet,
$d>0$, and let uniform coins on a finite alphabet give the wrong Boolean answer
with probability at most $g$. Suppose the table output on $P$ and a uniform seed exceeds the
uniform probability of no event by more than $e$. The simulator records $d$ answers per input
and fails with probability at most $2(g+e)$, including failures caused by tied votes.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.15, p. 177; The book proves error ≤2(γ+ε) for every k-source. Here the same bound uses event control for the given source, with ties and one call per label counted.
