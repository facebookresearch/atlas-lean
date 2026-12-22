# Normal play by order-preserving transfers

From a starting board $P$ of three natural sizes, a move picks two heaps of sizes $u\lt v$ and
moves a natural $t>0$ tokens from $v$ to $u$ provided $2t\le v-u$. The resulting sizes are
$u+t,v-t$ and the unchanged third size, sorted again. Thus equality after sharing is legal,
but reversal is not. The mover with no legal transfer loses.

## Sources

- N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2), arXiv:1506.06961v2 (11 May 2016), §1; equivalent sorted option sets are constructed here.
