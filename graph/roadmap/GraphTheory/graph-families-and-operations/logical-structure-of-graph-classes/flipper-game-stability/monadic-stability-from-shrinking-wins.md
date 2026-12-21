# Monadic stability from bounded wins in the shrinking game

Let $\mathcal C$ be a class of simple undirected graphs, finite or infinite.
Suppose that for every radius $r\in\mathbb N$ there is a $k\in\mathbb N$ such
that on every nonempty $G\in\mathcal C$ Flipper can force a win within $k$
rounds of the shrinking game with atomic flips.

Then $\mathcal C$ is monadically stable: in every unary expansion of the class,
each first-order formula $\varphi(\bar x;\bar y)$ has a uniform finite bound
on the lengths of its order patterns. The two blocks may be arbitrary finite
tuples.

Equivalently, if monadic stability fails, there is one radius at which for
every proposed round bound some nonempty member admits no Flipper strategy
winning within that bound.

## Depends on

- [The Flipper game at fixed radius](radius-flipper-game.md)
- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Bounded Flipper wins force a stable edge relation](edge-stability-from-flipper-wins.md)
- [Bounded Flipper wins force dependence for existential pairs](existential-dependence-from-flipper-wins.md)
- [Dependence for existential pairs excludes subdivision patterns](existential-dependence-excludes-patterns.md)
- [Stable edges and excluded patterns give finite separators](separators-from-excluded-patterns.md)
- [Separability bounds the confining game](confining-wins-from-separability.md)
- [Bounded confining wins imply flip-flatness](flip-flatness-from-confining-wins.md)
- [Flip-flatness characterizes monadic stability](flip-flatness-and-stability.md)

## Sources

- Gajarský et al., [*Flipper games for monadically stable graph classes*](https://arxiv.org/pdf/2301.13735v2), full version, Theorem 1.4 and Figure 1, p. 6, and Theorem 2.8, p. 13.
- Gajarský et al., [*Flipper Games for Monadically Stable Graph Classes*](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), ICALP 2023, Theorem 4, p. 128:4, Theorem 5, pp. 128:5–6, §2, p. 128:7, and §3, Figure 2, p. 128:9.
