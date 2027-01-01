# Configuration length for a machine that writes only nonblank symbols

Consider a deterministic Turing machine $M$ with one tape infinite in both directions. It has a finite state set $Q$,
a start state $q_0\in Q$, accepting states $F\subseteq Q$, a finite nonempty alphabet $D$ and a blank
$\bot\notin D$. Its partial transition function is

$$
\delta:Q\times(D\cup\{\bot\})\rightharpoonup Q\times D\times\{\mathrm{left},\mathrm{right}\}.
$$

Start in $q_0$ with the head on an entirely blank tape. Stop if the state is accepting or the transition on the
scanned symbol is undefined. Otherwise change state, write the indicated **nonblank** symbol and move one cell
in the indicated direction.

Encode a configuration reached on this run by listing the nonblank cells and the scanned cell, in tape order,
with the scanned cell listed only once. It carries the pair consisting of its symbol (possibly blank) and the
state. Every other cell carries just its symbol. The *configuration length* is the number of cells in this list;
the initial configuration has length one. The machine reaches *arbitrarily long configurations* if for each
$n\in\mathbb N$ some configuration reached on this run has length greater than $n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Burjons, F. Frei and M. Raszyk, *From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata*, LICS 2021, read in [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), §VI, Definition 18, the configuration representation following it and Corollary 20.
