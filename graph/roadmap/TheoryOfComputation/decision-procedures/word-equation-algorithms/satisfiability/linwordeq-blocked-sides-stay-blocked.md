# Blocked sides stay blocked during LinWordEq pair compression

Fix one LinWordEq phase and follow the solutions carried through its pair compressions by guesses that agree with them. A letter is **new** if it was introduced during this phase, so it is not eligible for compression by a partition of the phase's starting alphabet.

A variable is left blocked if its current value has length at most one or one of its first two letters is new; right blocked uses the last two letters. For an input index $i$, consider the positions whose dependency intervals contain $i$ and the part of the corresponding side of the solution word that those positions represent. The index is left blocked if at most one letter lies to the left of that part, or if one of the two letters immediately to its left is new. Define right blocked by looking to the right instead.

Once a variable becomes blocked on one side, it stays blocked on that side for the rest of the phase and can pop at most one more letter there. Once an index becomes blocked on one side, it stays blocked on that side and at most one more letter on that side can have its dependency interval extended by the index. This last bound is on extension of existing intervals, not on letters created by popping.

## Depends on

- [LinWordEq dependency intervals preserve order and substrings](linwordeq-dependency-interval-invariants.md)
- [LinWordEq compression transports solutions](linwordeq-compression-transports-solutions.md)

## Sources

- Artur Jeż, "Word Equations in Nondeterministic Linear Space", ICALP 2017, LIPIcs 80, Article 95, https://doi.org/10.4230/LIPIcs.ICALP.2017.95, Section 3.2, the blocked-side definitions and Lemma 9 (p. 95:8).
