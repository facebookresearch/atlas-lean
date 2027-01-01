# Attacker–Defender games on integer matrices of dimension four are undecidable

In two-player games where Defender and Attacker alternately apply their own integer matrices to a vector, or concatenate their own braids, no algorithm decides whether Attacker can force a return to the start; this holds for $4\times4$ matrices and for braids on three or five strands.

In an *Attacker–Defender game* two players move alternately from an initial position, Defender first in each round; Attacker wins if, whatever Defender plays, he reaches the target position after finitely many rounds (at least one move having been made, so a target equal to the start is not reached at time $0$), and Defender tries to prevent it. Matrices and vectors have integer entries; braids are given as words in the Artin generators $\sigma_i^{\pm1}$, and free group words as words over the group alphabet.

**Theorem (Halava, Harju, Niskanen and Potapov).**
1. *Matrix games.* Given finite sets of matrices in $\mathbb Z^{4\times4}$ for Attacker and for Defender and an initial vector $x_0\in\mathbb Z^4$, where each move multiplies the current vector by a matrix of the moving player, it is undecidable whether Attacker has a strategy to return to $x_0$.
2. *Braid games.* Given finite sets of braids for Attacker and Defender and an initial braid, where each move concatenates a braid of the moving player, it is undecidable whether Attacker can reach a braid isotopic to the trivial braid, for braids in $B_3$ starting from a non-trivial braid and for braids in $B_5$ starting from the trivial braid.
3. *Word games.* It is undecidable whether Attacker wins the weighted word game over a binary free group alphabet (words concatenated in the free group, plus an integer counter; target: the empty word with counter $0$), and the word game on pairs of words, one over a binary and one over a unary group alphabet.

## Depends on

- [Braid group on n strands](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/endomorphisms-of-braid-groups/braid-group.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of loop-free nine-state integer weighted automata on infinite words is undecidable](../../weighted-and-counter-omega-automata/integer-weighted-automata-on-infinite-words/loop-free-nine-state-automaton-universality.md)

## Expansion

In the published reduction (Section 4.1, Lemma 6 and Theorem 7 of the accepted journal manuscript), Defender supplies the letters of an infinite word one at a time while Attacker buffers a finite prefix using a separator symbol `#` and then simulates an accepting run of a loop-free nine-state integer weighted automaton backwards from its unique final state $q_4$ to $q_0$, canceling the buffered letters and accumulating transition weights; Attacker has a winning strategy iff the automaton is universal, which is undecidable. The run is encoded as a word game in a free group, with the counter as an integer; free group words embed injectively into $\mathbb Z^{2\times2}$ by the matrices $\left(\begin{smallmatrix}1&2\\0&1\end{smallmatrix}\right)$ and $\left(\begin{smallmatrix}1&0\\2&1\end{smallmatrix}\right)$, giving $4\times4$ matrices together with the counter, and into $B_3$ by $\sigma_1^4,\sigma_2^4$, with the counter carried by powers of the central braid $(\sigma_1\sigma_2\sigma_1)^2$. $B_5$ contains a direct product of two free groups of rank $2$, which carries the pair version of the word game.

## Sources

- Vesa Halava, Tero Harju, Reino Niskanen and Igor Potapov, "Weighted automata on infinite words in the context of Attacker–Defender games", *Information and Computation* 255, 2017, pp. 27–44, doi:[10.1016/j.ic.2017.05.001](https://doi.org/10.1016/j.ic.2017.05.001); accepted author manuscript ([University of Liverpool Repository eprint 3007966](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), accepted 24 April 2017): Section 4.1, Lemma 6 and Theorem 7, pp. 15–17 (weighted word game reduction); earlier arXiv:1411.4796v3 ([arXiv](https://arxiv.org/abs/1411.4796v3)): Section 4: Theorem 6 (weighted word game), Theorem 7 (word game on pairs of group words), Theorem 8 (matrix game), Definition 9 (braid groups) and Theorem 10 (braid game), with the proofs in the appendices.
