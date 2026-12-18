# Scalar formula for total variation

Let $n\ge1$ and start with $n$ cards labelled
$0,\dots,n-1$ in increasing order from top to bottom and, $t$ times in turn, choose a label
uniformly at random, independently of the earlier choices, and move that card to the top. Let $P_t$
be the law of the resulting deck, $U$ the uniform law on the $n!$ orders, $M$ the number of labels
never chosen and $R_t(s)=\sum_{m=0}^{s}m!\Pr(M=m)$. The total variation distance between $P_t$ and
$U$ equals $\sum_{j=0}^{n}\bigl(1/j!-[j\lt n]/(j+1)!\bigr)\max(1-R_t(j),0)$.

## Sources

- derived here by counting the uniform decks with each suffix length.
