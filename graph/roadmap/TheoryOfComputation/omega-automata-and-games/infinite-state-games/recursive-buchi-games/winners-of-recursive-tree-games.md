# Infinite branches determine the winners of the tree games

Let $T$ be a rooted recursive tree and $p\in\{0,1\}$. In the alternating game $G_p(T)$ from the root of $T$, player $p$ has a winning strategy if $T$ has an infinite branch, and player $1-p$ has a winning strategy if $T$ has no infinite branch. In particular, player 0 wins $G_0(T)$ exactly when $T$ has an infinite branch and wins $G_1(T)$ exactly when $T$ has none.

## Depends on

- [Alternating Büchi games from recursive trees](alternating-games-from-recursive-trees.md)

## Proof depends on

- [Recursive Büchi games and their winner problem](recursive-buchi-game.md) — Winning strategies and the infinite-play winning rule.

## Expansion

Every subdivision move is forced. Only player $p$ can choose whether to proceed to a child in the tree or to take the edge, via its subdivision, to the added cycle. If there is an infinite branch, player $p$ can follow it. For $p=0$ this visits accepting tree vertices infinitely often. For $p=1$ it avoids both accepting cycle vertices and therefore wins for player 1.

If there is no infinite branch, a play cannot keep taking tree edges forever, since its successive tree vertices would then form an infinite branch. The arena has no dead ends, so every play eventually enters and stays on the added cycle. That cycle has no accepting vertices for $p=0$ and consists entirely of accepting vertices for $p=1$. In either case all plays are won by player $1-p$, who can play the forced move at every turn.

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [Multi-Buffer Simulations for Trace Language Inclusion](https://arxiv.org/html/1609.04098v1), GandALF 2016, *Electronic Proceedings in Theoretical Computer Science* 226, §4, proof of Theorem 6, the winner characterizations for the two tree games.
