# The exact hidden switch inventory

For each transition, the minimum up-flow is
the positive part of the observed increase and the minimum down-flow is the positive part
of its decrease. A compatible pair of flows adds the same nonnegative integer $h_i$ to
both minima. If there is at least one transition, a profile exists exactly when the
initial and final counts agree with their bloc totals and the sum of the minimum up-flows
is at most $B$. In that case *every* allocation of the remaining $B$ minus that minimum
among the transition gaps works. It is unique for a given flow pair and is recovered as
the smaller of the two flows at each date. Only the first $n$ transitions are constrained.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes a voting rule on profiles. The sharp inverse for single-crossing bundled ballots is proved here.
