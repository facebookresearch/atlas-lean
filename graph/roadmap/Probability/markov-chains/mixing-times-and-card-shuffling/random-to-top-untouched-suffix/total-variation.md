# Exact total variation by observed suffix

Let $n\ge1$ and start with $n$ cards labelled
$0,\dots,n-1$ in increasing order from top to bottom and, $t$ times in turn, choose a label
uniformly at random, independently of the earlier choices, and move that card to the top. Let $P_t$
be the law of the resulting deck, $U$ the uniform law on the $n!$ orders, $M$ the number of labels
never chosen and $R_t(s)=\sum_{m=0}^{s}m!\Pr(M=m)$. For a deck $\sigma$ let $S(\sigma)$ be the
largest $m\le n$ such that its bottom $m$ cards increase from top to bottom. The total variation
distance between $P_t$ and $U$ is $\sum_{j=0}^{n} U(S=j)\,\max(1-R_t(j),0)$, where $U(S=j)$ is the
number of decks $\sigma$ with $S(\sigma)=j$, divided by $n!$.

## Sources

- derived here by grouping the positive uniform-minus-shuffled deficits.
