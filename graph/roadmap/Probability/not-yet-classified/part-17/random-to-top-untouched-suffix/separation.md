# Separation in terms of the untouched count

Let $n\ge1$ and start with $n$ cards labelled
$0,\dots,n-1$ in increasing order from top to bottom and, $t$ times in turn, choose a label
uniformly at random, independently of the earlier choices, and move that card to the top. Let $P_t$
be the law of the resulting deck, $U$ the uniform law on the $n!$ orders and $M$ the number of
labels never chosen. The separation distance of $P_t$ from $U$ equals $1-\Pr(M=0)-\Pr(M=1)$.

## Sources

- derived here from the suffix likelihood; `separationDistance` is the finite PMF distance.
