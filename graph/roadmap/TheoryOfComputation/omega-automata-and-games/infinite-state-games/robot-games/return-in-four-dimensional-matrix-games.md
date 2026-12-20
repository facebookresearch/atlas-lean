# Returning to the starting vector in a four-dimensional matrix game is undecidable

Defender and Attacker have finite sets of $4\times4$ integer matrices. From an initial integer row vector $x_0$, a move by matrix $M$ sends the current row $x$ to $xM$. Defender moves first in each round. No algorithm decides whether Attacker can force a return to $x_0$ after a positive number of moves. The reduction already uses $x_0=(1,0,1,0)$ and matrices of determinant one, with at least two moves for each player.

## Proof idea

The proof starts with a word-pair game whose initial and target pairs are both the identity. It puts the two encoded word matrices in the two diagonal blocks of a $4\times4$ matrix. On these blocks, $(1,0)$ returns to itself exactly when its word reduces to the identity. Thus a return of the four-coordinate row tests both words at the same time.

## Depends on

- [Winning an Attacker–Defender reachability game](attacker-defender-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Returning to the identity in a game on two binary free groups is undecidable](identity-return-in-binary-word-pair-games.md)
- [A row vector detects identity on the encoded word subgroup](row-stabilizer-of-encoded-free-group-words.md)

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §4.3, Theorem 12 and its fixed-vector construction; [arXiv:1411.4796v3](https://arxiv.org/abs/1411.4796v3), §4.3, Theorem 8 and Appendix B.
