# Sorted board after a transfer

Given three sorted natural pile sizes, a selected pair $u\le v$ and a natural amount $t$
with $0\lt t$ and $2t\le v-u$, increase $u$ by $t$, decrease $v$ by $t$, and sort all three
sizes again. The formula uses natural differences $\max(a-b,0)$ and is used as a legal move
only for amounts satisfying these bounds.

## Sources

- N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2), arXiv:1506.06961v2 (11 May 2016), §1, for the transfer rule; the encoding is defined here.
