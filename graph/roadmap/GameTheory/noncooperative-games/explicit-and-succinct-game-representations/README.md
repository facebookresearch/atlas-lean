# Explicit and succinct game representations

A finite game can be given explicitly, by a payoff for every player and every strategy profile, or succinctly, by an input from which polynomial-time algorithms compute the number of players, the numbers of strategies and each payoff. Polynomial-time algorithms for correlated equilibria of succinct games assume two properties of the representation: polynomial type and the polynomial expectation property. The pages follow C. H. Papadimitriou and T. Roughgarden, *Computing correlated equilibria in multi-player games* (J. ACM 2008), §§2 and 4.1, and A. X. Jiang and K. Leyton-Brown, *Polynomial-time computation of exact correlated equilibrium in compact games* (Games Econ. Behav. 2015), §2.

- [Explicit encoding and size of finite games](explicit-encoding-and-size-of-finite-games.md)
- [Succinct game](succinct-game.md)
- [Succinct game of polynomial type](polynomial-type.md)
- [Polynomial expectation property](polynomial-expectation-property.md)

## Related topics

- [Explicit finite game with rational payoffs](../explicit-game.md): the explicit encoding in Lean.
- [Size of an explicit game](../size.md): its binary size, with rational payoffs in lowest terms.
- [Explicit bimatrix game with rational payoffs](../explicit-bimatrix.md): the two-player case.
- [Size of an explicit bimatrix game](../size-2.md)
- [Graphical games](../nash-s-theorem/graphical-games/README.md): a succinct representation.
- [Polymatrix games](../nash-s-theorem/polymatrix-games/README.md): a succinct representation.
- [Congestion game](../potential-games/congestion-game.md): a succinct representation.
- [CE polytope and linear-programming computation](../correlated-equilibria/ce-polytope-and-linear-programming-computation.md): correlated equilibria of games given explicitly.
