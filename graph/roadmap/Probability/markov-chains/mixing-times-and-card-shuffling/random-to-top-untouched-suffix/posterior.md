# Conditional count from a displayed deck

Let $n\ge1$ and start with $n$ cards labelled
$0,\dots,n-1$ in increasing order from top to bottom and, $t$ times in turn, choose a label
uniformly at random, independently of the earlier choices, and move that card to the top. Let $P_t$
be the law of the resulting deck, $M$ the number of labels never chosen, $S(\sigma)$ the largest
$m\le n$ such that the bottom $m$ cards of a deck $\sigma$ increase from top to bottom, and
$R_t(s)=\sum_{k=0}^{s}k!\Pr(M=k)$. For a deck $\sigma$, the probability that the resulting deck is
$\sigma$ and $M=m$, divided by $P_t(\sigma)$, equals $m!\Pr(M=m)/R_t(S(\sigma))$ if $m\le S(\sigma)$
and $0$ if $m>S(\sigma)$. Division by zero is read as zero.

## Sources

- derived here by division of the finite joint and deck masses.
