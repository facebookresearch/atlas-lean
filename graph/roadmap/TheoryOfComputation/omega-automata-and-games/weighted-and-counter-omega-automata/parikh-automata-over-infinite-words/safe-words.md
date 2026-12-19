# Safe words of a finite-word Parikh automaton

Let $P=(\mathcal A,C)$ be a Parikh automaton with input alphabet $\Sigma$, accepting states $F$, and a semilinear constraint $C$ on sums of transition vectors. Its finite-word language $L(P)$ contains a word if there is a run on that word ending in $F$ with vector sum in $C$. A *safe word* of $P$ is an infinite word $w\in\Sigma^\omega$ such that $w_0\cdots w_{n-1}\in L(P)$ for every $n\ge 0$. This includes the empty prefix: the initial state must belong to $F$ and the zero vector to $C$.

## Depends on

- [Parikh automata and their transition vectors](parikh-automata-over-infinite-words.md)

## Proof depends on

None.

## Sources

- S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, [“Parikh Automata over Infinite Words”](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40), FSTTCS 2022, §2, p. 40:4 (finite-word acceptance), and Appendix A, definition immediately before Lemma 21, p. 40:17.
