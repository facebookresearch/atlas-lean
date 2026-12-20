# The first layer of an M-connected network is strongly connected

If a two-layer network
`(A, B)` on the nodes `ι` is M-connected (`IsMConnected`), then its first layer, with a link
`j → i` when `A i j > 0`, is strongly connected: for all nodes `a` and `b` there is a path from `a`
to `b` along its links (`Relation.ReflTransGen`).

## Sources

- F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact adaption during epidemics: a multilayer network formulation approach", IEEE Transactions on Network Science and Engineering 6 (2019), Section 3.2, the paragraph after Definition 5, which states, for a finite set of nodes, that both layers being strongly connected is necessary for M-connectivity.
