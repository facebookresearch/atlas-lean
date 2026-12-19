# Accumulated utility along an entry order

Fix player-dependent actions $s_i$ and a real utility table for each finite participating set,
depending only on its members' actions. An entry list is written with its latest arrival first.
Its total is zero for the empty list; otherwise add the last entrant's utility in the resulting
population to the total for the earlier list. Only lists of distinct labels represent entries.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Remark 4.4.5, p. 87, suggests summing entrants' utilities. Exercise 4.19, p. 97, asks only for a one-deletion extension. The list convention and recursive sum for separately supplied population utilities are defined here.
