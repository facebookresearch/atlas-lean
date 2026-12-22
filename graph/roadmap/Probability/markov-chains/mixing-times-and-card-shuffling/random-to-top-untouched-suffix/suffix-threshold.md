# An optimal test is a cutoff in suffix length

Let $n\ge1$ and start with $n$ cards labelled
$0,\dots,n-1$ in increasing order from top to bottom and, $t$ times in turn, choose a label
uniformly at random, independently of the earlier choices, and move that card to the top. Let $P_t$
be the law of the resulting deck and $U$ the uniform law on the $n!$ orders. For a deck $\sigma$ let
$S(\sigma)$ be the largest $m\le n$ such that its bottom $m$ cards increase from top to bottom.
There is $k\le n$ such that the total variation distance between $P_t$ and $U$ equals
$U(S\le k)-P_t(S\le k)$.

## Sources

- derived here from monotonicity of the finite suffix likelihood.
