# Starting an active turn inside an even kernel is losing

For a finite board of undirected edge labels with endpoint map $p$ and fixed start $s$, let
$K$ contain $s$, be independent, and have even incidence from every outside vertex (counting
labels). If the current token is any $x$ in $K$ and play is active, its next player cannot win.
This applies at initial placement and to residual boards; no move at all is a loss.

## Sources

- Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §3, Lemma 7 (initial simple-graph position); the residual labelled version is proved here.
