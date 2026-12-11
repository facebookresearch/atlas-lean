# Returning to the trivial five-strand braid is undecidable

In $B_5$, given finite sets of braid words for Defender and Attacker, it is undecidable whether Attacker can force a return to the trivial braid when the initial braid is itself trivial. Defender moves first and each player appends on the right. The occurrence at time zero is not a return.

## Proof idea

The reduction embeds the two binary free groups of an identity-to-identity word-pair game as a direct product inside $B_5$. Right multiplication by a move pair becomes composition with its braid. A product braid is trivial exactly when both coordinate words reduce to the identity.

## Depends on

- [The braid game](braid-game.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Returning to the identity in a game on two binary free groups is undecidable](identity-return-in-binary-word-pair-games.md)
- [Two rank-two free groups in the five-strand braid group](two-free-factors-in-the-five-strand-braid-group.md)

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §4.4, Theorem 14, five-strand case and its proof; [arXiv:1411.4796v3](https://arxiv.org/abs/1411.4796v3), §4.3, Theorem 10 and Appendix B.
