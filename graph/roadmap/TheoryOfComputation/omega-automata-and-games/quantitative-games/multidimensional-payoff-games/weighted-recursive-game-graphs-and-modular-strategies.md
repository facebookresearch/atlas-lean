# Weighted recursive game graphs and modular strategies for mean-payoff objectives

A *weighted recursive game graph* with $k$ dimensions is a tuple of game modules $A_0,A_1,\dots,A_n$. Each module $A_i$ has finitely many nodes, at least one, with a unique entry node and a possibly empty set of exit nodes, a finite set of *boxes*, each labelled by the index of one of the modules $A_1,\dots,A_n$, which it calls, a partition of its nodes and boxes between player 1 and player 2, and a transition relation from nodes and returns of boxes to nodes and calls of boxes. A *call* of a box $b$ is the pair of $b$ and the entry node of the module that $b$ calls, and a *return* of $b$ is the pair of $b$ and an exit node of that module. Every transition carries a weight in $\mathbb Z^k$. Play begins in the module $A_0$, at its entry node. The game is *hierarchical* when no module calls itself, directly or through other modules.

A configuration is a stack of boxes together with a node or a return. At a node the owner of the node picks a transition, and at a return $(b,x)$ the owner of the box $b$ does. A transition to a node moves to that node in the same module; a transition to a call $(b,e)$ pushes $b$ onto the stack and moves to the entry $e$ of the module that $b$ calls; when play reaches an exit $x$ of a called module, the box $b$ on top of the stack is popped and play continues at the return $(b,x)$, a step of weight $\vec 0$. These configurations and moves form the global game graph. The *local history* of a play prefix is the sequence of nodes and returns visited in the current invocation of the current module, from its entry, leaving out the inside of completed calls. A play that reaches a configuration with no move is lost by player 1.

A *modular strategy* of player 1 consists of local strategies $\tau_i$, one for each module, where $\tau_i$ chooses the next transition of $A_i$ from the local history alone, and so not from the calling context; player 2 plays general strategies on the global game graph. Player 1 wins a play when its lim-inf mean payoff ($\mathrm{MeanPayoff}^-$ of the [classical quantitative objectives](../classical-quantitative-objectives.md), taken in each dimension) is $\ge 0$ in every dimension. In the *modular winning strategy problem* one must decide whether some modular strategy of player 1 makes him win the play from the starting node against every strategy of player 2.

## Depends on

- [Shortest-path, mean-payoff, total-payoff, energy and discounted-payoff objectives](../classical-quantitative-objectives.md)
- [Modular games on recursive game graphs](../../infinite-state-games/modular-games-on-recursive-game-graphs/modular-games-on-recursive-game-graphs.md)
- [Arenas, strategies and memory structures](../../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)

## Proof depends on

None.

## Sources

- Krishnendu Chatterjee and Yaron Velner, *Hyperplane separation technique for multidimensional mean-payoff games*, *Journal of Computer and System Sciences* 88, 2017, pp. 236–259, doi:[10.1016/j.jcss.2017.04.005](https://doi.org/10.1016/j.jcss.2017.04.005); read in arXiv:1210.3141v2 ([arXiv](https://arxiv.org/abs/1210.3141v2)), whose numbering and pages are used: Section 4, the definitions of weighted recursive game graphs, configurations, local histories, the global game graph, plays and modular strategies, and the modular winning strategy problem, pp. 19–20, with the lim-inf mean-payoff objective of Section 2, p. 4.
- Conventions: three conventions are the page's own. The owner of a box chooses at its returns; a module's set of exits may be empty, as in the module of the source's reduction that has none, although the source's definition asks for at least one exit; and a play that reaches a configuration with no move is lost by player 1.
