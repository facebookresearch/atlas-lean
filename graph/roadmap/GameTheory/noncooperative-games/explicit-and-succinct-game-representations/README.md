# Explicit and succinct game representations

A finite game can be given explicitly, by a payoff for every player and every strategy profile, or succinctly, by an input from which polynomial-time algorithms compute the number of players, the numbers of strategies and each payoff. Polynomial-time algorithms for correlated equilibria of succinct games assume that the representation has the polynomial expectation property and is of polynomial type. The pages follow C. H. Papadimitriou and T. Roughgarden, *Computing correlated equilibria in multi-player games* (J. ACM 2008), §§2 and 4.1, and A. X. Jiang and K. Leyton-Brown, *Polynomial-time computation of exact correlated equilibrium in compact games* (Games Econ. Behav. 2015), §2.

- [Succinct game](succinct-game.md)
- [Succinct game of polynomial type](polynomial-type.md)
- [Polynomial expectation property](polynomial-expectation-property.md)

## Size conventions

A finite game is given explicitly by the number $n$ of players, the strategy sets and, for every player and every strategy profile, a
rational payoff in binary; its size is the total bit length. Bimatrix games are the case $n = 2$. Succinct representations (graphical,
polymatrix, congestion, action-graph games) have their own size measures, and complexity statements name the encoding. For results on
correlated equilibria of succinct games, two assumptions are stated explicitly: polynomial type (the numbers of players and of
strategies per player are polynomial in the representation size) and the polynomial expectation property (each player's expected
utility under a product distribution can be computed in time polynomial in the representation size and in the bit size of the
distribution). The source bounds that time by the representation size alone; the bit size of the distribution is included here
because the algorithm must read the distribution.

Jiang and Leyton-Brown (§2, p. 7 of the authors' copy) assume nonnegative integer utilities, each encodable in at most $\log_2 u$ bits for the largest utility $u$, measure an instance of a game representation by the amount of data needed to specify it, and give the normal form, a table of $n \prod_p |S_p|$ utilities, size $\Theta(n \prod_p |S_p|)$; Papadimitriou and Roughgarden (§2, p. 14:6) take integer utilities. Neither writes rational payoffs in binary or defines the size as the total bit length.

## Related topics

- [Explicit finite game with rational payoffs](../explicit-game.md): the explicit encoding in Lean.
- [Size of an explicit game](../size.md): its binary size, with rational payoffs in lowest terms.
- [Explicit bimatrix game with rational payoffs](../explicit-bimatrix.md): the two-player case.
- [Size of an explicit bimatrix game](../size-2.md)
- [Graphical games](../nash-s-theorem/graphical-games/README.md): a succinct representation.
- [Polymatrix games](../nash-s-theorem/polymatrix-games/README.md): a succinct representation.
- [Congestion game](../potential-games/congestion-game.md): a succinct representation.
- [Exact linear optimization over correlated equilibria](../correlated-equilibria/exact-linear-optimization-over-correlated-equilibria.md): correlated equilibria of games given explicitly.

## Sources

- ATLAS, `MathlibExt.GameTheory.ExplicitGame`: `ExplicitGame`, `ExplicitGame.ratBitLength`, `ExplicitGame.headerBitLength`, `ExplicitGame.tableBitLength`, `ExplicitGame.size` and `ExplicitBimatrix.size_eq` (explicit rational games and their binary size).
- A. X. Jiang and K. Leyton-Brown, *Polynomial-time Computation of Exact Correlated Equilibrium in Compact Games* (arXiv:1011.0253v1; Games Econ. Behav. 2015), §2 (the polynomial-type and polynomial-expectation assumptions, following Papadimitriou and Roughgarden). <https://arxiv.org/pdf/1011.0253> The published version, *Games and Economic Behavior* 91 (2015), 347–359, doi:10.1016/j.geb.2013.02.002, was read in the authors' copy, <https://www.cs.ubc.ca/~kevinlb/papers/2013-exactCE.pdf>, whose §2 is on pp. 7–8.
- Computing Correlated Equilibria in Multi-Player Games — Papadimitriou and Roughgarden. <https://ranger.uta.edu/~weems/NOTES6319/PAPERSONE/papadimitriou.pdf> Background reference. *Journal of the ACM* 55(3), Article 14 (2008), doi:10.1145/1379759.1379762, §2, pp. 14:6–14:7, and §4.1, p. 14:11.
