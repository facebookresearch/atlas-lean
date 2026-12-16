# Winning after a reinforcement

Short has already won if the reinforced edges $S$ join
the terminals. Otherwise Cut moves on the nonempty free set $F$; for every deletion Short must
be able to reinforce a different free edge and force a win on the smaller board. Each move
permanently removes the chosen edge from the free set. The inductive condition describes a
finite winning strategy against every legal choice of Cut.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 1.2.12, for the game; the recursive formulation of a winning strategy is this definition's.
