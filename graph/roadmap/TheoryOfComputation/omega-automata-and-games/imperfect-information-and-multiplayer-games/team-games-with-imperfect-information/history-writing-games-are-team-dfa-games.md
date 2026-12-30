# History-writing games are team DFA games

There is an algorithm that computes, from a deterministic single-tape Turing machine $M$ and an input word $w$, an instance $D$ of the [team DFA game](the-team-dfa-game-and-its-communication-variant.md) such that the existential team has a forced win on $D$ if and only if the team has a forced win in the [history-writing game](history-writing-game-for-two-players.md) for $M$ and $w$.

## Depends on

- [The team DFA game and its communication variant](the-team-dfa-game-and-its-communication-variant.md)
- [The history-writing game for two players with private signals](history-writing-game-for-two-players.md)

## Expansion

The proof codes one round of the history-writing game by a fixed number of rounds with one bit per player.

## Sources

- M. Coulombe and J. Lynch, "Characterizing the decidability of finite state automata team games with communication", in *GandALF 2022*, Electronic Proceedings in Theoretical Computer Science 370, pp. 213–228, 2022, doi:10.4204/EPTCS.370.14; in the numbering of arXiv:2209.10324v1, Definition 1 in Section 1.1 (not read; unverified), for the team DFA game.
- The reduction is derived here.
