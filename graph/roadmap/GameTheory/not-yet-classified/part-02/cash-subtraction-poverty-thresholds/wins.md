# Winning by legal, paid removals

For a nonempty finite set of positive integer removal sizes, let $n,d,e$ be nonnegative
integers: the heap size, active player's cash and opponent's cash. A winning move chooses an
allowed $a\le n$ with $a\le d$, leaving the opponent to move from $(n-a,e,d-a)$. Both
differences are natural subtraction, $\max(n-a,0)$ and $\max(d-a,0)$. A player who cannot
remove and pay loses, even if stones remain.

## Sources

- Gasarch, Purtilo and Ulrich, [*NIM with Cash*](https://arxiv.org/pdf/1511.04035v1), 12 November 2015, Definition 1.6 and Notation 1.7.
