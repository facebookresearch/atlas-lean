# Unbraiding from a nontrivial three-strand braid is undecidable

In $B_3$, given a nonidentity initial braid and finite sets of braid words for Defender and Attacker, it is undecidable whether Attacker can force a visit to the identity braid. Defender makes the first move; each player appends a braid from its own set on the right.

## Proof idea

The reduction starts with a binary weighted word game having a nonempty reduced initial word and initial weight zero. Its two free generators are sent to $\sigma_1^4$ and $\sigma_2^4$; an integer $k$ is carried by the $k$th power of the central full twist $(\sigma_1\sigma_2\sigma_1)^2$. The initial braid is therefore nontrivial, and the trivial braid represents exactly the empty word with weight zero.

## Depends on

- [The braid game](braid-game.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The binary weighted word game is undecidable](binary-weighted-word-game-undecidability.md)
- [Fourth powers of the Artin generators in the three-strand braid group](fourth-powers-in-the-three-strand-braid-group.md)

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §4.4, Theorem 14, three-strand case and its proof; [arXiv:1411.4796v3](https://arxiv.org/abs/1411.4796v3), §4.3, Theorem 10 and Appendix B.
