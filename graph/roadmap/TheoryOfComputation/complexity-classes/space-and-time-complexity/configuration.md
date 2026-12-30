# Configurations of a multi-tape Turing machine

Fix $k,n\in\mathbb N$, a set $Q$ of running states and a set $\Gamma$ of tape symbols.
Adjoin a distinct halting state and a blank symbol, respectively. For inputs of length $n$,
a *configuration* records:

- the state, running or halted;
- the position of the read-only input head in $\{0,\ldots,n+1\}$, with the input in positions
  $1,\ldots,n$ and blanks at both ends;
- for each of the $k$ work tapes, a head position in $\mathbb Z$ and a symbol or blank at
  every cell of $\mathbb Z$.

The input word and the write-only output are not part of this record. For the empty input
both input positions are blank. No finiteness condition is imposed on $Q$, $\Gamma$ or the
set of non-blank cells.
