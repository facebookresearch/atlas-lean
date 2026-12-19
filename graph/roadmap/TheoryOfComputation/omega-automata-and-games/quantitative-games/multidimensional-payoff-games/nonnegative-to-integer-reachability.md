# From nonnegative counters to integer-vector reachability

The two-counter argument cited by Chatterjee and Velner starts with a game with nonnegative counters. The proof obligation is to make explicit its adaptation to the game on $\mathbb Z^2$, in which an edge may take a coordinate below zero and player 1 must reach the zero vector at a vertex owned by player 1. An expansion should identify the source and target game instances, the correspondence of winning strategies in both directions, and the treatment of moves that are disabled under nonnegative-counter semantics.

## Depends on

- [Zero reachability at a player-1 vertex in an integer-vector game](integer-vector-zero-reachability.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) (the undecidable machine problem used in the nonnegative-counter argument).

## Sources

- K. Chatterjee and Y. Velner, [“Hyperplane separation technique for multidimensional mean-payoff games”](https://doi.org/10.1016/j.jcss.2017.04.005), *Journal of Computer and System Sciences* 88 (2017), 236–259. [arXiv:1210.3141v2](https://arxiv.org/abs/1210.3141v2), §4.1, proof of Lemma 16.
- P. A. Abdulla, A. Bouajjani and J. d'Orso, [“Deciding monotonic games”](https://doi.org/10.1007/978-3-540-45220-1_1), *CSL 2003*, LNCS 2803, 1–14, §7 (the VASS safety game and the two-counter-machine construction).
