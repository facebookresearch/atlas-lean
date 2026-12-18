# Conditional second-round reward

In a finite two-player repetition with the most recent public move recorded first, this pure
plan for player one stays silent in round two if player zero was silent in round one. It
confesses at every other decision. The test uses only past moves, not the current choice.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 4.4, p. 95, asks about the repeated confession game of Example 4.1.1. This history-dependent opponent for testing the dominance claim is defined here.
