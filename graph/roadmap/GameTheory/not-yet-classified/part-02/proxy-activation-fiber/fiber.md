# All direct-voter sets consistent with an observed proxy profile

Every root and
every voter whose observed ballot differs from the parent's observed ballot must be active.
Only voters whose own direct ballot agrees with their observed ballot may be active. If
one mandatory voter is ineligible, no configuration realizes the observations. Otherwise
every set between the mandatory and eligible sets works. Hence there are exactly $2^k$
configurations, where $k$ counts eligible nonmandatory voters. Each of those voters can
independently cast directly or delegate without changing any resolved vote. The statement
allows multiple roots, arbitrary branching and more than two ballot choices.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes voting on profiles. The inverse characterization and count of proxy configurations are proved here.
