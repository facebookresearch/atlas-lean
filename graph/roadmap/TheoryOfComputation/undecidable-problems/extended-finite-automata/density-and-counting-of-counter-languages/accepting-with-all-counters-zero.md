# Reversal-bounded counter machines can accept with all counters zero

Let $M$ be a nondeterministic one-way $l$-reversal-bounded $k$-counter machine, as on the page on [reversal-bounded counter machines](reversal-bounded-counter-machines.md). There is a nondeterministic one-way $l$-reversal-bounded $k$-counter machine $M'$, computable from $M$, with $L(M')=L(M)$, such that every accepting computation of $M'$ ends with all counters zero.

The bound $l$ does not grow. For each counter, $M'$ may freeze it only before the first simulated step of $M$ or immediately after a simulated step of $M$ that decrements it; it then empties the counter by stationary decrements before resuming the simulation, and from then on only records in its finite control whether the counter of $M$ would be zero. A counter that $M$ never decrements is frozen before the first step, when it is already zero.

## Depends on

- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md): the machine model, acceptance with the head on the end-marker, and the count of reversals on accepting computations.

## Proof depends on

- A finite record of $k$ bits per state stays finite, so the new state set is finite (plain text).
- [Reversal count](reversal-count.md): reversals count the changes between successive nonzero moves of a counter, ignoring steps that leave it unchanged.
- In a sequence of counter moves, appending further decrements right after a decrement, or deleting a final run of increments, does not increase the number of alternations between increasing and decreasing (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
