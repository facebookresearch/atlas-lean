# A subdominion avoiding the top priority

In a subgame on $U$ of a finite max-parity game without self-loops and with positive
priorities, let $D$ be a nonempty [dominion](dominions-in-parity-subgames.md) of player
$P$. Suppose the priority of every vertex of $D$ is at most an integer $d$ whose parity
is that of the opponent of $P$.

Then there exists a nonempty $C \subseteq D$ which is a dominion of $P$ in the same
subgame on $U$ and in which every priority is strictly below $d$. The bound on
priorities is required only on $D$, and $d$ need not occur there.

## Depends on

- [Dominions in parity subgames](dominions-in-parity-subgames.md)
- [Opponent](../../parity-games/opponent.md)

## Proof depends on

- [Winning is prefix independent](../../parity-games/won-by-drop-iff.md)

## Sources

- K. Lehtinen, P. Parys, S. Schewe and D. Wojtczak, [*A Recursive Approach to Solving Parity Games in Quasipolynomial Time*](https://lmcs.episciences.org/8953), *Logical Methods in Computer Science* 18(1:8), 2022, §2, Lemma 2.3 and its proof, p. 8:4.
