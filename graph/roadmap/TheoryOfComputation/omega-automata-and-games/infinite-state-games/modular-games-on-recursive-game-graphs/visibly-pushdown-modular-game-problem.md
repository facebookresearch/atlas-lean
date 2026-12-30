# Visibly pushdown modular games

In a visibly pushdown modular game the winning condition is a visibly pushdown automaton that reads the labels of a play tagged by call, return or internal moves, so that its stack moves with the calls and returns made in the play; when the automaton is finite-state, the game is an ω-modular game.

Let $G$ be a [recursive game graph](modular-games-on-recursive-game-graphs.md) over a set $AP$ of atomic propositions, with labelling $\eta$, and let $\Sigma = 2^{AP}$ and $\hat\Sigma = \Sigma \times \{\mathit{call}, \mathit{ret}, \mathit{int}\}$.

- The *tagged word* of a play $s_0 s_1 \cdots$ of $G$, with $s_i = (\alpha_i, u_i)$, is the infinite word $(\eta(u_0), t_0)(\eta(u_1), t_1) \cdots$ over $\hat\Sigma$, where $t_i$ is $\mathit{call}$ if $u_i$ is a call, $\mathit{ret}$ if $u_i$ is a return and $\mathit{int}$ otherwise.
- A *visibly pushdown modular game* $\langle G, P \rangle$ pairs $G$ with a [Büchi or co-Büchi visibly pushdown automaton](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/buchi-and-co-buchi-visibly-pushdown-automata.md) $P$ over $\hat\Sigma$, which may be deterministic, nondeterministic or universal. A modular strategy of player 0 is *winning* in it if $P$ accepts the tagged word of every play that conforms to the strategy. The *visibly pushdown modular game problem* is to decide, for a given $\langle G, P \rangle$, whether some modular strategy of player 0 is winning.
- When the winning condition is instead a finite-state automaton $B$ over $\Sigma$ with a single initial state, read with the Büchi or co-Büchi condition and deterministically or universally as above for automata without a stack, the *ω-modular game* $\langle G, B \rangle$ is the modular game whose winning condition is the set of infinite words over $\Sigma$ accepted by $B$, read on the untagged word $\eta(u_0)\eta(u_1)\cdots$ of each play. The *ω-modular game problem* is to decide, for a given $\langle G, B \rangle$, whether some modular strategy of player 0 is winning there.

## Depends on

- [Modular games on recursive game graphs](modular-games-on-recursive-game-graphs.md)
- [Büchi and co-Büchi visibly pushdown automata](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/buchi-and-co-buchi-visibly-pushdown-automata.md)

## Proof depends on

None.

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161, pp. 260–274, 2014, doi:10.4204/EPTCS.161.22, read as arXiv:1408.5969v1, the proceedings version, <https://arxiv.org/abs/1408.5969v1>: Section 2, the word of a play and modular games (p. 264), and Section 4, visibly pushdown games on recursive game graphs and the two decision problems, for visibly pushdown and for finite-state winning conditions (p. 266).
