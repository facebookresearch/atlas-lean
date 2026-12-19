# Executed sequence of joint actions

For two players with Boolean actions, a pure plan prescribes an action after each public history.
Given a pair of plans, an initial history $h$ (newest joint move first) and a natural number $n$
of rounds still to play, record the next $n$ joint moves in chronological order. Each joint move
is observed before the next round. False denotes confession and true denotes silence.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 4.4, p. 95, asks about finite repetition; §6.4, p. 129, describes publicly revealed joint actions. The chronological trace for contingent plans is defined here.
