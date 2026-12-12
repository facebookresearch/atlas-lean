# A strongly connected intersection graph gives M-connectivity

Let `(A, B)` be a two-layer
network on the nodes `ι`, and give its intersection graph a link `j → i` when `A i j > 0` and
`B i j > 0`. If the intersection graph is strongly connected, that is, for all nodes `a` and `b`
there is a path from `a` to `b` along its links (`Relation.ReflTransGen`), then `(A, B)` is
M-connected (`IsMConnected`).

## Sources

- F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact adaption during epidemics: a multilayer network formulation approach", IEEE Transactions on Network Science and Engineering 6 (2019), Section 3.2, the paragraph after Definition 5, which states this sufficient condition for a finite set of nodes.
