# Every move out of the kernel admits a legal return to the kernel

Let $K$ be an edge-count even kernel containing the start $s$ on a finite undirected labelled
board $F$. For any active token $x\in K$ and any traversal $e$ from $x$ to $w$, that move
cannot finish the game. There is a distinct surviving edge from $w$ to some $y\in K$; deleting
both used edges leaves $K$ an even kernel. The reply may itself win immediately.

## Sources

- Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §3, Lemma 7; explicit reply and residual invariant proved here.
