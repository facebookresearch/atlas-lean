# Three-candidate instant runoff with fixed tie priority

From a finite multiset of strict rankings on labels $0,1,2$, eliminate a candidate of smallest
first-place count, choosing the largest label if tied. Each ballot then favors the higher of
the two remaining candidates. The larger head-to-head count wins, with the smaller label
winning a tied final. These priorities stay fixed when the electorate changes.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of 13 December 2016, §13.6, p. 221, gives the elimination and majority rule. Exercise 13.6, p. 231, asks for a participation failure; the tie choices are defined here.
