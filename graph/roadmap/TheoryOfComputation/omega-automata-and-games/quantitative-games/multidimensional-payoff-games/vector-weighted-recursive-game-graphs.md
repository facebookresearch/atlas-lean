# Vector-weighted recursive game graphs

A vector-weighted recursive game graph consists of finitely many game modules $A_0,\ldots,A_s$ and a weight in $\mathbb Z^d$ on each transition, where $d$ is the number of coordinates. Module $A_0$ is initial. Each module $A_i$ has a finite nonempty set of nodes, designated entries and exits, and boxes. Each box $b$ names a module $A_j$ other than $A_0$. A call $(b,e)$ specifies an entry $e$ of $A_j$; a return $(b,x)$ specifies an exit $x$ of $A_j$. A local transition goes from a node or return to a node or call. The nodes and boxes are partitioned between the two players; at a return the owner of the box chooses the outgoing transition.

A configuration records the stack of outstanding boxes and the current node. Calling pushes the box and enters the called module; exiting returns through the top box at the corresponding return. The game begins with empty stack at the entry of $A_0$. Chatterjee and Velner use a single entry per module without loss of generality. The called modules have exits; in their three-module construction the initial module has none. A graph is *hierarchical* if its calls are not recursive: its module call graph is acyclic.

## Depends on

- [Modular games on recursive game graphs](../../infinite-state-games/modular-games-on-recursive-game-graphs/modular-games-on-recursive-game-graphs.md)

## Proof depends on

None.

## Sources

- K. Chatterjee and Y. Velner, [“Hyperplane separation technique for multidimensional mean-payoff games”](https://doi.org/10.1016/j.jcss.2017.04.005), *Journal of Computer and System Sciences* 88 (2017), 236–259. [arXiv:1210.3141v2](https://arxiv.org/abs/1210.3141v2), §4, “Weighted recursive game graphs” and “Configurations, paths and local history”; §4.1, construction before Observation 1 and Theorem 4.
