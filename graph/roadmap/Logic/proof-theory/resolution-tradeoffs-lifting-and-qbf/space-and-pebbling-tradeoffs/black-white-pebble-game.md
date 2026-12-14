# The black-white pebble game

The black-white pebble game on a directed graph with a target vertex places black pebbles on vertices whose predecessors are pebbled and white pebbles anywhere, removes white pebbles once predecessors are pebbled, and ends with one black pebble on the target. The price minimizes the maximum number of pebbles used, with value zero when no complete pebbling exists.

Let $G$ be a directed graph on a set $V$ and $z \in V$ a target vertex; the source takes $G$ acyclic with unique sink $z$. A vertex $u$ is an immediate predecessor of $v$ if $G$ has an edge from $u$ to $v$. A **configuration** is a pair $\mathbb{P} = (B, W)$ of disjoint finite sets of black and white pebbled vertices. The rules are:

1. if all immediate predecessors of an empty vertex $v$ carry pebbles, a black pebble may be placed on $v$ (in particular on any source);
2. a black pebble may be removed from any vertex at any time;
3. a white pebble may be placed on any empty vertex at any time;
4. if all immediate predecessors of a white-pebbled vertex $v$ carry pebbles, the white pebble on $v$ may be removed (in particular from any source).

A **complete black-white pebbling** of $G$ with target $z$ is a sequence $\mathcal{P} = \{\mathbb{P}_0, \dots, \mathbb{P}_\tau\}$ with $\mathbb{P}_0 = (\emptyset, \emptyset)$ and $\mathbb{P}_\tau = (\{z\}, \emptyset)$ in which each configuration follows from the previous one by one rule. Its **time** is $\tau$ and its **space** is $\max_{0 \le t \le \tau} |B_t \cup W_t|$. The **black-white pebbling price** $\mathit{BW}\text{-}\mathit{Peb}(G,z)$ is the minimum space of a complete black-white pebbling of $G$ with target $z$, read as $0$ if there is none; restricting to $W_t = \emptyset$ for all $t$ gives black pebblings and the **black pebbling price** $\mathit{Peb}(G,z)$, also read as $0$ if there is none.

## Related topics

- [The pebbling prices are minima](../is-least-bw-pebbling-price-and-black-peb.md): when $V$ is finite and $G$ is acyclic (no vertex reaches itself by a directed walk of positive length), $G$ has a complete black pebbling with target $z$, and both prices are the spaces of pebblings of least space.

## Remarks

Black pebbles model values computed and stored, white pebbles model guesses that must later be verified. Pebbling formulas of DAGs encode the game, and the time-space trade-offs of pebblings (for example those of Lengauer and Tarjan, and of Carlson and Savage) are what substitution theorems transfer to resolution length-space trade-offs. There are DAGs on $n$ vertices of fan-in $2$ whose black-white pebbling price is $\Theta(n / \log n)$ (Gilbert and Tarjan).

## Sources

- J. Nordström, "Pebble games, proof complexity, and time-space trade-offs", *Logical Methods in Computer Science* 9(3:15), 2013, doi:10.2168/LMCS-9(3:15)2013, arXiv:1307.3913v3 (Definition 2.10, Section 2.3).
