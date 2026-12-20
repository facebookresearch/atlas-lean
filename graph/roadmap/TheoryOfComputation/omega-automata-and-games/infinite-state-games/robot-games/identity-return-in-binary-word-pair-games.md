# Returning to the identity in a game on two binary free groups is undecidable

Let $F$ and $G$ each be free on two generators. Given finite move sets for the players in $F\times G$, with every Defender move of the form $(v,\varepsilon)$, no algorithm decides whether Attacker can force a return to $(\varepsilon,\varepsilon)$ starting from that same pair. Defender moves first, and a return must occur after at least one move.

## Proof idea

The reduction uses four successive plays of the word game with a unary weight coordinate. Distinct state alphabets and border letters distinguish the four plays and enforce their cyclic order. A successful cycle cancels both components; the construction prevents failed plays from canceling each other's residual words. Finally both finite group alphabets are encoded by binary ones.

## Depends on

- [The word game on pairs of free-group words](word-game-on-pairs.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability for word pairs with a unary second alphabet](word-game-with-a-unary-second-component.md)
- [Encoding a finite group alphabet with two generators](binary-encoding-of-a-free-group.md)

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §4.2, Theorem 9 and its proof; compare the four-copy construction following Theorem 7 of [arXiv:1411.4796v3](https://arxiv.org/abs/1411.4796v3).
