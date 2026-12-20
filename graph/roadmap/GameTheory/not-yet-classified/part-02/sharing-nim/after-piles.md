# Decoded sizes after a legal transfer

Fix natural sizes $a,a+x,a+x+y$, a selected pile pair, and a natural amount $t$ with
$2t$ at most the pair's size difference. After decoding the sorted successor, its three
sizes are a permutation of the original three with $t$ added at the destination and $t$
removed at the source. The untouched pile can switch places in the sorted order. The zero
amount leaves the board unchanged.

## Sources

- N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2), arXiv:1506.06961v2 (11 May 2016), §1, sharing moves; the permutation check is proved here.
