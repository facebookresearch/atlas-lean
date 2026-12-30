# The modular mean-payoff game of a reachability game

Let $G$ be a [reachability game over $\mathbb Z^k$](reachability-games-over-integer-vectors.md) with weight function $w$, initial vector $\vec\nu$ and initial vertex $v_0$. Its *modular mean-payoff game* is the hierarchical [weighted recursive game graph](weighted-recursive-game-graphs-and-modular-strategies.md) $\langle A_0,A_1,A_2\rangle$ with $2k+2$ dimensions defined as follows; for vectors $\vec x,\vec y\in\mathbb Z^k$ and integers $s,t$, $(\vec x,\vec y,s,t)$ denotes the vector in $\mathbb Z^{2k+2}$ with these blocks of coordinates.

- $A_0$ has no exit and calls $A_1$ and then $A_2$ in an endless cycle; all its transitions have weight $\vec 0$.
- $A_1$ belongs to player 1 and has three nodes: its entry, its exit and a middle node, with transitions of weight $\vec0$ from the entry to the middle node and from the middle node to the exit, and a self-loop on the middle node of weight $(\vec0,\vec0,+1,-1)$.
- $A_2$ has as nodes its entry, its exit, the vertices of $G$ with their owners, and a further node $v^*$ of player 1. The entry moves to $v_0$ with weight $(\vec\nu,-\vec\nu,0,0)$, every edge $e$ of $G$ becomes a transition of weight $(w(e),-w(e),-1,+1)$, every vertex of player 1 in $G$ moves to $v^*$ with weight $\vec0$, and $v^*$ has a self-loop of weight $(\vec0,\vec0,-1,+1)$ and a transition of weight $\vec0$ to the exit.

Each of $A_1$ and $A_2$ has a single exit.

## Depends on

- [Reachability games over integer vectors](reachability-games-over-integer-vectors.md)
- [Weighted recursive game graphs and modular strategies for mean-payoff objectives](weighted-recursive-game-graphs-and-modular-strategies.md)

## Proof depends on

None.

## Sources

- Krishnendu Chatterjee and Yaron Velner, *Hyperplane separation technique for multidimensional mean-payoff games*, *Journal of Computer and System Sciences* 88, 2017, pp. 236–259, doi:[10.1016/j.jcss.2017.04.005](https://doi.org/10.1016/j.jcss.2017.04.005); read in arXiv:1210.3141v2 ([arXiv](https://arxiv.org/abs/1210.3141v2)), whose numbering and pages are used: Section 4.1, the reduction from reachability games over $\mathbb Z^k$, with Figures 9–11, pp. 20–22.
