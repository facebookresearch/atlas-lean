# A fixed distance list sweeps the path without a repeat

For any natural number $m$ and any start $x$ in the finite path on $0,\ldots,m$, there is one
list of $m$ distances chosen before play. For each natural $t\le m$ and every vertex sequence
$p$ starting at $x$ whose first $t$ responses are legal, there is a full legal play $q$ agreeing
with $p$ through time $t$. Its $m+1$ visited vertices have no duplicates and include every path
vertex. Thus no legal choice of direction can strand the token, and at $t=m$ the conclusion
applies to the Director's actual complete play. For $m=0$ the request list is empty.

## Sources

- P. Devlin, E. Meger, A. Raz and Polymath REU Participants, [*The Explorer-Director Game on Graphs*](https://arxiv.org/pdf/2104.09451v1), arXiv:2104.09451v1 (19 April 2021), §4, Theorem 4.4, pp. 9–10; the prefix-extension statement and the singleton case are made explicit here.
