# Robot games

In a robot game the moves add integer vectors. The games below also have a reachability objective, but their moves can instead append group words or act on a vector by matrix multiplication.

- [Two-dimensional robot games are undecidable](two-dimensional-robot-games-are-undecidable.md)

## Game and word encodings

- [Winning an Attacker–Defender reachability game](attacker-defender-reachability.md)
- [The weighted word game](weighted-word-game.md)
- [Encoding a finite group alphabet with two generators](binary-encoding-of-a-free-group.md)
- [Universality for loop-free nine-state integer weighted automata](loop-free-weighted-automaton-universality.md)
- [The binary weighted word game is undecidable](binary-weighted-word-game-undecidability.md)
- [The word game on pairs of free-group words](word-game-on-pairs.md)
- [Undecidability for word pairs with a unary second alphabet](word-game-with-a-unary-second-component.md)
- [Returning to the identity in a game on two binary free groups is undecidable](identity-return-in-binary-word-pair-games.md)

## Matrix and braid games

- [A row vector detects identity on the encoded word subgroup](row-stabilizer-of-encoded-free-group-words.md)
- [Returning to the starting vector in a four-dimensional matrix game is undecidable](return-in-four-dimensional-matrix-games.md)
- [The braid game](braid-game.md)
- [Fourth powers of the Artin generators in the three-strand braid group](fourth-powers-in-the-three-strand-braid-group.md)
- [Embedding a free word and its integer weight in the three-strand braid group](weighted-word-embedding-in-three-strand-braids.md)
- [Unbraiding from a nontrivial three-strand braid is undecidable](unbraiding-from-a-nontrivial-three-strand-braid.md)
- [Two rank-two free groups in the five-strand braid group](two-free-factors-in-the-five-strand-braid-group.md)
- [Returning to the trivial five-strand braid is undecidable](return-to-the-trivial-five-strand-braid.md)

The word-game reductions of Halava, Harju, Niskanen and Potapov start with universality of integer weighted automata on infinite words. The [arXiv:1411.4796v3](https://arxiv.org/abs/1411.4796v3) account describes reverse acceptance. In the [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf) (§4.1), Attacker waits for an accepting prefix and then simulates its run in reverse. The integer counter suffices for a supplied starting word; the return games use two binary word coordinates.
