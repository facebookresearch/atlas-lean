# Reachability games over the integer plane are undecidable

No algorithm decides, given a [reachability game over $\mathbb Z^2$](reachability-games-over-integer-vectors.md) and an initial vertex $v_0$, whether player 1 wins the game from $v_0$ (Lemma 16).

## Depends on

- [Reachability games over integer vectors](reachability-games-over-integer-vectors.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-dimensional robot games are undecidable](../../infinite-state-games/robot-games/two-dimensional-robot-games-are-undecidable.md)
- [Robot games as reachability games over the integer plane](robot-games-as-reachability-games-over-the-integer-plane.md), for the computable reduction that preserves the winner

## Sources

- Krishnendu Chatterjee and Yaron Velner, *Hyperplane separation technique for multidimensional mean-payoff games*, *Journal of Computer and System Sciences* 88, 2017, pp. 236–259, doi:[10.1016/j.jcss.2017.04.005](https://doi.org/10.1016/j.jcss.2017.04.005); read in arXiv:1210.3141v2 ([arXiv](https://arxiv.org/abs/1210.3141v2)), whose numbering and pages are used. Chatterjee and Velner state the lemma (Section 4.1, Lemma 16, p. 20) and support it only by remarking that the undecidability argument for such games over $\mathbb N^2$, which they attribute to Abdulla, Bouajjani and d'Orso, carries over to $\mathbb Z^2$ (p. 21); the proof is derived here.
