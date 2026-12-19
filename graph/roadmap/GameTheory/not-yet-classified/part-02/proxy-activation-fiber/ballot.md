# Resolved ballot in a rooted delegation forest

Each voter has a fixed direct
ballot and a designated proxy. Roots designate themselves and vote directly. A nonroot
may vote directly when activated; otherwise its ballot follows its proxy, including any
further delegation. The level decreases on every nontrivial parent step, so every ballot
terminates. For bookkeeping an admissible direct-voter set must explicitly include roots.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Definition 13.2.1, p. 218, uses a profile as input to a voting rule. The resolution of a rooted delegation profile is defined here.
