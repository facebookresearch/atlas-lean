# Infinite plays of the confining game

Fix $r\in\mathbb N$ and take a nonempty simple undirected graph on which, for every $k$, Flipper cannot force a win of the radius-$r$ confining game with quantifier-free definable separation within $k$ rounds. Suppose also that every countable family of first-order formulas in one free variable, with parameters from the graph, is satisfied by one vertex if any finitely many of its members are satisfied together. Then the game has an infinite legal play in which every arena has at least two vertices, Flipper marks exactly the vertices of a countable elementary subgraph that contains all moves of Localizer, and some vertex outside this subgraph lies in every arena.

## Idea

For each number of rounds one first-order sentence says that Flipper wins within it. So if all these sentences fail, a move after which Flipper still cannot force a win within any number of rounds is described by a countable family of formulas, and Localizer can find one. Meanwhile Flipper marks a whole countable elementary subgraph, one vertex per round. A flip separates a marked vertex from all other vertices, so a vertex that stays in every arena is never marked.

## Statements

- [An infinite confining play with a survivor outside the marked vertices](an-infinite-confining-play-with-a-survivor-outside-the-marked-vertices.md)
- [The confining game is described by first-order formulas](the-confining-game-is-first-order.md)
- [Separation over a larger marked set, and isolating a marked vertex](marked-vertices-and-larger-marked-sets-in-separation.md)

## Background

- [The Flipper game and monadic stability](../flipper-game-stability/README.md)
